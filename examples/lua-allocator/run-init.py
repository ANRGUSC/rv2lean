from struct import unpack
from unicorn import Uc, UC_ARCH_RISCV, UC_MODE_RISCV32, UC_HOOK_CODE
from unicorn.riscv_const import *
from elftools.elf.elffile import ELFFile
import json

with open("lua.elf","rb") as f:
    elf = ELFFile(f)
    syms = {s.name:s["st_value"] for s in elf.get_section_by_name(".symtab").iter_symbols()}
    u = Uc(UC_ARCH_RISCV, UC_MODE_RISCV32)
    u.mem_map(0,0x100000)
    for s in elf.iter_segments():
        if s["p_type"]=="PT_LOAD" and s["p_filesz"]:
            u.mem_write(s["p_vaddr"],s.data())
    u.reg_write(UC_RISCV_REG_GP,syms["__global_pointer$"])
    u.reg_write(UC_RISCV_REG_TP,syms["__tls_base"])

def word(a):
    return unpack("<I",bytes(u.mem_read(a,4)))[0]

rows=[]
def hook(u,p,n,_):
    if p==syms["sys_semihost"]:
        a0=u.reg_read(UC_RISCV_REG_A0)
        assert a0 in (0x10,0x11,0x30,0x31), ("unexpected host operation", a0)
        if a0==0x30:
            u.mem_write(u.reg_read(UC_RISCV_REG_A1),(100).to_bytes(8, "little"))
        reply = {0x10: 1, 0x11: 42, 0x30: 0, 0x31: 1000}[a0]
        # Fixed clock/time inputs; no host file I/O.
        u.reg_write(UC_RISCV_REG_A0,reply)
        u.reg_write(UC_RISCV_REG_PC,u.reg_read(UC_RISCV_REG_RA))
    if p==syms["luaM_free_"]:
        l,block,size=[u.reg_read(x) for x in (UC_RISCV_REG_A0,UC_RISCV_REG_A1,UC_RISCV_REG_A2)]
        g=word(l+16)
        row={"L":l,"block":block,"size":size,"g":g,"allocator":word(g),"ud":word(g+4),
             "gcdebt":word(g+12),"free_list":word(syms["__malloc_free_list"]),"chunk_size":word(block-4) if block else None}
        assert row["allocator"]==syms["l_alloc"],row
        rows.append(row)

u.hook_add(UC_HOOK_CODE,hook)
def call(name,*args):
    end=0x8000
    u.reg_write(UC_RISCV_REG_RA,end)
    u.reg_write(UC_RISCV_REG_SP,syms["__stack"])
    for x,a in zip((UC_RISCV_REG_A0,UC_RISCV_REG_A1,UC_RISCV_REG_A2),args):
        u.reg_write(x,a)
    u.emu_start(syms[name],end,count=3000000)
    assert u.reg_read(UC_RISCV_REG_PC)==end,(name,hex(u.reg_read(UC_RISCV_REG_PC)))
    return u.reg_read(UC_RISCV_REG_A0)

L=call("luaL_newstate")
assert L and word(word(L+16))==syms["l_alloc"]
call("lua_close",L)
for r in rows[:12]:
    print(json.dumps({k:hex(v) if v is not None else None for k,v in r.items()}))
assert any(r["block"] and not r["free_list"] for r in rows),rows
