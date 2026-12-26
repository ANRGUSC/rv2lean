"""Find the RV32IMC instructions an entry can reach, at their original addresses.

This search is an untrusted hint. Lean decodes every listed word again, checks
that each direct successor is listed and executes JALR with the target the
registers hold. A target outside the list stops the model.
"""
from hashlib import sha256
import io

from elftools.elf.elffile import ELFFile

from cfg import BRANCH
from firmware import require

LINK = (1, 5)          # ra and the alternate link register of the calling convention
LIMIT = 16384
RUN = 64               # instructions in one Lean definition


class Search:
    """Recursive descent from the entry over one executable segment."""

    def __init__(self, base, code, entry, data, decode):
        self.base, self.entry, self.data = base, entry, data
        # Any halfword can start an instruction. The Lean decoder reads each distinct word once.
        words = {}
        for i in range(0, len(code)-1, 2):
            w = int.from_bytes(code[i:i+4], "little")
            if w & 3 != 3:
                words[base+i] = w & 0xffff
            elif i+4 <= len(code):
                words[base+i] = w
        unique = sorted(set(words.values()))
        ops = dict(zip(unique, decode(list(map(str, unique)), "tools/DecodeC.lean"), strict=True))
        self.words, self.ops = words, {pc: ops[w] for pc, w in words.items()}
        self.end = base+len(code)
        self.rows, self.pairs, self.sites, self.stops = set(), {}, {}, {}
        self.taken = {a for base, b in data for a in pointers(base, b) if self.inside(a)}

    def inside(self, a):
        """A code address where at least one instruction or a trap starts."""
        return a in self.words and (self.ops[a] is not None or not self.words[a])

    def width(self, pc):
        return 4 if self.words[pc] & 3 == 3 else 2

    def follow(self, start):
        """Add everything reached from `start` by direct edges."""
        todo = [(start, None)]
        while todo:
            pc, prev = todo.pop()
            known = pc in self.rows
            if pc in self.stops or (known and prev is None):
                continue
            require(pc in self.words, f"direct transfer or fall-through leaves the executable segment at {pc:#x}"
                    + (f" from {prev:#x}" if prev else ""))
            op = self.ops[pc]
            if op is None or op.op in ("ecall", "ebreak", "fence"):
                why = ("illegal instruction" if not self.words[pc] else
                       op.op if op else "unsupported instruction")
                require(why != "unsupported instruction" and why != "fence", f"{why} at {pc:#x}")
                self.stops[pc] = why
                continue
            after = pc+self.width(pc)
            if op.op == "jalr":
                rd, rs, off = op.args
                before = self.ops[prev] if prev is not None and prev+4 == pc else None
                if before and before.op == "auipc" and before.args[0] == rs and rs:
                    dest = (prev+before.args[1]*4096+off) & 0xfffffffe
                    if self.pairs.get(pc) != dest:
                        self.pairs[pc] = dest
                        todo.append((dest, pc))
                elif not known and not (rd == 0 and rs in LINK and off == 0):
                    self.sites[pc] = None
            if known:
                continue
            self.rows.add(pc)
            require(len(self.rows) <= LIMIT, f"more than {LIMIT} reachable instructions")
            if op.op in BRANCH or op.op == "jal":
                todo.append((pc+op.args[-1], pc))
            if op.op not in ("jal", "jalr") or op.args[0]:
                todo.append((after, pc))

    def materialized(self):
        """Code addresses built by LUI/ADDI or AUIPC/ADDI in the instructions found so far."""
        for pc in self.rows:
            op = self.ops[pc]
            if op.op not in ("lui", "auipc"):
                continue
            value = (op.args[1]*4096 + (pc if op.op == "auipc" else 0)) % 2**32
            yield value
            # The ADDI need not be next to it, but it follows in the same straight line.
            at = pc+self.width(pc)
            for _ in range(16):
                step = self.ops[at] if at in self.rows else None
                if step is None or step.op in BRANCH or step.op in ("jal", "jalr"):
                    break
                if step.op == "addi" and step.args[1] == op.args[0]:
                    yield (value+step.args[2]) % 2**32
                at += self.width(at)

    def before(self, pc):
        """The preceding instructions, nearest first, as long as control can fall through."""
        for _ in range(32):
            pc = next((p for p in (pc-2, pc-4) if p in self.rows and p+self.width(p) == pc), None)
            if pc is None or self.ops[pc].op in ("jal", "jalr"):
                return
            yield pc

    def table(self, site):
        """Targets of a bounded switch: target = word[table + 4*index], index compared with a constant."""
        def definition(reg, line):
            """The nearest write of a register and what precedes it."""
            for k, pc in enumerate(line):
                op = self.ops[pc]
                if op.op not in BRANCH and op.op not in ("sb", "sh", "sw") and op.args[0] == reg:
                    return pc, op, line[k+1:]
            return None, None, []

        def constant(reg, line):
            if reg == 0:
                return 0
            pc, op, rest = definition(reg, line)
            if op is None:
                return None
            if op.op in ("lui", "auipc"):
                return (op.args[1]*4096 + (pc if op.op == "auipc" else 0)) % 2**32
            if op.op == "addi" or (op.op == "add" and 0 in op.args[1:]):
                source, extra = (op.args[1:] if op.op == "addi" else (sum(op.args[1:]), 0))
                value = constant(source, rest)
                return None if value is None else (value+extra) % 2**32
            return None

        rd, reg, off = self.ops[site].args
        if rd or off:
            return None
        _, load, line = definition(reg, list(self.before(site)))
        if load is None or load.op != "lw":
            return None
        _, total, line = definition(load.args[1], line)
        if total is None or total.op != "add":
            return None
        for table, scaled in (total.args[1:], total.args[:0:-1]):
            start = constant(table, line)
            _, shift, rest = definition(scaled, line)
            if start is None or shift is None or shift.op != "slli" or shift.args[2] != 2:
                continue
            index = shift.args[1]
            for k, pc in enumerate(rest):
                op = self.ops[pc]
                size = None
                if op.op == "bltu" and op.args[1] == index:
                    limit = constant(op.args[0], rest[k+1:])
                    size = None if limit is None else limit+1
                elif op.op == "bgeu" and op.args[0] == index:
                    size = constant(op.args[1], rest[k+1:])
                if size:
                    return self.entries((start+load.args[2]) % 2**32, size)
                if op.op not in BRANCH and op.op not in ("sb", "sh", "sw") and op.args[0] == index:
                    break
        return None

    def entries(self, start, size):
        for base, data in self.data:
            if base <= start and start+4*size <= base+len(data):
                at = start-base
                words = {int.from_bytes(data[i:i+4], "little") for i in range(at, at+4*size, 4)}
                return sorted(words) if all(map(self.inside, words)) else None
        return None

    def run(self):
        self.follow(self.entry)
        self.tables, followed = {}, set()
        while True:
            for site in sorted(self.sites.keys()-self.tables.keys()):
                self.tables[site] = self.table(site)
                for a in self.tables[site] or ():
                    self.follow(a)
            if self.sites.keys()-self.tables.keys():
                continue
            if all(self.tables.values()):
                break
            # Some target is computed elsewhere. Any address the program takes may be the one.
            self.taken |= {a for a in self.materialized() if self.inside(a)}
            fresh = self.taken-followed
            if not fresh:
                break
            followed |= fresh
            for a in sorted(fresh):
                self.follow(a)
        taken = sorted(followed)
        for site, table in self.tables.items():
            require(table or taken, f"no candidate target for the indirect transfer at {site:#x}")
            self.sites[site] = table or taken
            # The same JALR may also be entered from its AUIPC.
            self.pairs.pop(site, None)
        return self


def pointers(base, data):
    """Aligned data words. The caller keeps the values that lie in the code."""
    for i in range(-base % 4, len(data)-3, 4):
        yield int.from_bytes(data[i:i+4], "little")


def generate_reached(raw, name, selection, report, decode, lit):
    f = ELFFile(io.BytesIO(raw))
    require(f["e_flags"] == 1, "--reached needs an RV32IMC image")
    low, entry, *_ = selection
    segments = [(p["p_vaddr"], p.data(), p["p_flags"] & 1, p["p_offset"])
                for p in f.iter_segments() if p["p_type"] == "PT_LOAD"]
    base, code, _, offset = next(s for s in segments if s[2] and s[0] <= low < s[0]+len(s[1]))
    found = Search(base, code, entry, [s[:2] for s in segments if not s[2]], decode).run()
    pcs = sorted(found.rows)
    report["selection"] = dict(entry=hex(entry), segment=hex(base), offset=offset,
                               segment_bytes=len(code), segment_sha256=sha256(code).hexdigest())
    report["reached"] = dict(
        instructions=len(pcs), bytes=sum(map(found.width, pcs)),
        direct_pairs={hex(k): hex(v) for k, v in sorted(found.pairs.items())},
        indirect={hex(k): dict(kind="table" if found.tables[k] else "address taken",
                               targets=list(map(hex, v))) for k, v in sorted(found.sites.items())},
        stops={hex(k): v for k, v in sorted(found.stops.items())})

    chunks = []
    for pc in pcs:
        if not chunks or len(chunks[-1]) == RUN or chunks[-1][-1]+found.width(chunks[-1][-1]) != pc:
            chunks.append([])
        chunks[-1].append(pc)
    def row(pc):
        op = found.ops[pc]
        return f"⟨{pc:#x}, {found.words[pc]:#x}, {found.width(pc)}, .{op.op} {' '.join(map(lit, op.args))}⟩"
    runs = "\n".join(f"def run{i} : C.Reached.Run := ⟨{c[0]:#x}, {c[-1]:#x}, [\n    " +
                     ",\n    ".join(map(row, c)) + " ]⟩\n" for i, c in enumerate(chunks))
    known = sum(1 << (pc-pcs[0]) for pc in pcs)
    listing = lambda xs: "["+", ".join(map(hex, xs))+"]"
    taken = next((found.sites[k] for k, v in found.tables.items() if not v), [])
    sites = ",\n    ".join(f"({k:#x}, {listing(v) if found.tables[k] else 'taken'})"
                           for k, v in sorted(found.sites.items()))
    pairs = ", ".join(f"({k:#x}, {v:#x})" for k, v in sorted(found.pairs.items()))
    return f"""-- RV32IMC code that the entry can reach. A PC outside `image` stops the run.
-- ELF SHA-256 {sha256(raw).hexdigest()}  file offset {offset}
-- Executable segment SHA-256 {sha256(code).hexdigest()}
import RV2Lean.Reached
import RV2Lean.Rules

open Machine.RiscV RV2Lean
namespace {name}
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

{runs}
def entry : Nat := {entry:#x}

def image : C.Reached.Code := [{", ".join(f"run{i}" for i in range(len(chunks)))}]

theorem checked : C.Reached.Decoded image := by decide +kernel

def lifted (stop fuel : Nat) (s : State) : Outcome :=
  drive (C.Reached.dispatch image) stop fuel s

theorem correspondence (stop fuel : Nat) (s : State) :
    drive (C.Reached.machine image) stop fuel s = lifted stop fuel s := by
  rw [C.Reached.specialize checked]
  rfl

/-- Transfer a returning run to any full image that holds the words above. -/
theorem full_correspondence {{rom : C.Reached.Rom}} (loaded : C.Reached.Loaded image rom)
    {{stop fuel : Nat}} {{s t : State}} (h : lifted stop fuel s = .returned t) :
    drive (C.Reached.full rom) stop fuel s = .returned t :=
  loaded.returned ((correspondence stop fuel s).trans h)

/-- Code addresses found in data words or built by the reached code. -/
def taken : List Nat := {listing(taken)}

def transfers : C.Reached.Transfers where
  pairs := [{pairs}]
  sites := [
    {sites} ]
  stops := {listing(sorted(found.stops))}

def known : Nat := {known:#x}

theorem closed : C.Reached.Closed image transfers {pcs[0]:#x} known := by
  constructor <;> decide +kernel

/-- Where a step can go. An indirect site goes wherever its register points. -/
theorem step_closed {{s t : State}} (h : C.Reached.dispatch image s = some t) (ok : t.trap = none) :
    C.Reached.Listed image t.pc ∨ t.pc ∈ transfers.stops ∨
      ∃ r, C.Reached.find image s.pc = some r ∧ (C.Reached.isReturn r.op = true ∨
        s.pc ∈ transfers.pairs.map Prod.fst ∨ s.pc ∈ transfers.sites.map Prod.fst) :=
  closed.step h ok

"""+f"end {name}\n"
