"""One call of a compiled function: RISC-V ILP32 argument placement, and a reference run in Unicorn 2.1.4.

Unicorn is QEMU's translator and shares no code with RV2Lean. All of RAM, all registers and the exit are compared."""
import io, random, struct
from elftools.elf.elffile import ELFFile
from unicorn import Uc, UcError, UC_ARCH_RISCV, UC_MODE_RISCV32, UC_PROT_ALL, UC_PROT_READ, UC_PROT_EXEC
from unicorn.riscv_const import UC_RISCV_REG_X0, UC_RISCV_REG_PC

WIDTH = {'u8': 1, 'u16': 2, 'u32': 4, 'u64': 8, 'i8': 1, 'i16': 2, 'i32': 4, 'i64': 8, 'void': 0}
RET, STACK, LOW, HIGH, TIMEOUT = 0x20000000, 8192, 0x1000, 0x8000, 20_000_000


class Elf:
    def __init__(self, path):
        self.raw = path.read_bytes()
        e = ELFFile(io.BytesIO(self.raw))
        self.entry = e['e_entry']
        self.segs = [(s['p_vaddr'], s['p_memsz'], s.data().ljust(s['p_memsz'], b'\0'), s['p_flags'])
                     for s in e.iter_segments() if s['p_type'] == 'PT_LOAD' and s['p_memsz']]
        self.text = next(s for s in self.segs if s[3] & 1)

    def code(self, a, n):
        return self.text[2][a - self.text[0]:a - self.text[0] + n]


class Call:
    """Registers, stack arguments and region addresses. Everything the ABI leaves open is random but fixed."""

    def __init__(self, name, k, params, sample):
        rng = random.Random(f'rv2lean-call:{name}:{k}')
        self.scalars, self.regions = sample
        self.regs = [0] + [rng.getrandbits(32) for _ in range(31)]
        self.sp, self.stack, core = LOW + STACK, b'', 0

        def word(v):
            nonlocal core
            if core < 8:
                self.regs[10 + core] = v & 0xffffffff
                core += 1
            else:
                self.stack += struct.pack('<I', v & 0xffffffff)
        # the regions come after the stack arguments, in random order, at any alignment
        a, order = self.sp + 64 + rng.randrange(1, 64), list(range(len(self.regions)))
        rng.shuffle(order)
        self.addr = [0] * len(order)
        for r in order:
            self.addr[r] = a
            a += len(self.regions[r]) + rng.randrange(1, 24)
        if a > HIGH:
            raise ValueError('regions do not fit')
        si, ri = iter(self.scalars), iter(self.addr)
        for p in params:
            if p['kind'] == 'region':
                word(next(ri))
                continue
            n, v = WIDTH[p['kind']], next(si)
            if n == 8:   # a pair of registers of any parity, on the stack aligned to 8 bytes
                if core >= 8 and len(self.stack) % 8:
                    self.stack += bytes(4)
                word(v)
                word(v >> 32)
            else:
                word(v - (1 << 8 * n) if p['kind'][0] == 'i' and v >> (8 * n - 1) & 1 else v)
        if len(self.stack) > 64:
            raise ValueError('too many stack arguments')
        self.regs[1], self.regs[2] = RET, self.sp

    def line(self, width):
        """The call as `contract-replay` reads it."""
        j = lambda xs: ','.join(xs) or '-'
        return ' '.join([f'{RET:x}', f'{width:x}', j(f'{x:x}' for x in self.regs), self.stack.hex() or '-',
                         j(f'{x:x}' for x in self.scalars), j(f'{x:x}' for x in self.addr),
                         j(r.hex() or '.' for r in self.regions)])


class Reference:
    def __init__(self, elf):
        top = max([HIGH] + [a + n for a, n, _, f in elf.segs if not f & 1])
        ram = bytearray((a * 73 + (a >> 8) * 151 + 41) & 0xff for a in range(top))
        for a, n, d, f in elf.segs:
            if not f & 1:
                ram[a:a + n] = d
        self.uc, self.entry, self.base = Uc(UC_ARCH_RISCV, UC_MODE_RISCV32), elf.entry, bytes(ram)
        self.uc.mem_map(0, (top + 0xfff) & ~0xfff, UC_PROT_ALL)
        for a, n, d, f in elf.segs:
            if f & 1:
                self.uc.mem_map(a & ~0xfff, (n + 0x1fff) & ~0xfff, UC_PROT_READ | UC_PROT_EXEC)
                self.uc.mem_write(a, bytes(d))
        self.uc.mem_map(RET, 0x1000, UC_PROT_READ | UC_PROT_EXEC)

    def memory(self, call):
        m = bytearray(self.base)
        m[call.sp:call.sp + len(call.stack)] = call.stack
        for a, r in zip(call.addr, call.regions):
            m[a:a + len(r)] = r
        return m

    def run(self, call):
        uc, bad = self.uc, None
        uc.mem_write(0, bytes(self.memory(call)))
        for i in range(1, 32):
            uc.reg_write(UC_RISCV_REG_X0 + i, call.regs[i])
        try:
            uc.emu_start(self.entry, RET, timeout=TIMEOUT)
        except UcError as e:
            bad = f'trap: {e}'
        pc = uc.reg_read(UC_RISCV_REG_PC)
        if not bad and pc != RET:
            bad = f'no return: stopped at {pc:#x}'
        return bad or 'return', [uc.reg_read(UC_RISCV_REG_X0 + i) for i in range(32)], bytes(uc.mem_read(0, len(self.base)))

    def differs(self, call, line):
        """What differs between this run and one result line of the model. Empty if they agree."""
        x, n, pc, regs, size, diff, pre, post = line.split('|')
        ux, ur, um = self.run(call)
        mem = self.memory(call)
        for d in filter(None, diff.split(',')):
            a, v = map(int, d.split(':'))
            mem[a] = v
        bad = [w for w, b in (('exit', x != ux), ('pc', int(pc) != RET), ('registers', list(map(int, regs.split(','))) != ur),
                              ('memory', bytes(mem) != um)) if b]
        return f"{' and '.join(bad)}: reference {ux}, model {x}" if bad else ''
