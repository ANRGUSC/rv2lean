"""Compare every generated proof PC with the full, unmodified Lua ELF."""
from pathlib import Path
from io import BytesIO
import re
from elftools.elf.elffile import ELFFile

elf = ELFFile(BytesIO(Path("lua.elf").read_bytes()))
text, = [x for x in elf.iter_segments() if x["p_type"]=="PT_LOAD" and x["p_flags"]==5]
base, data = text["p_vaddr"], text.data()
lean = Path("rv2lean/Pilot.lean").read_text()
pcs = [int(p,16) for p in re.search(r"locations := \[([^\]]*)\]",lean)[1].split(",")]
cells = re.findall(r"\((0x\w+), (0x\w+), (0x\w+), (0x\w+)\)",
                   re.search(r"text := \[([^\]]*)\]",lean)[1])
for p, parts in zip(pcs,cells,strict=True):
    assert data[p-base:p-base+4] == bytes(int(b,16) for b in parts),hex(p)
print(f"Verified {len(pcs)} selected instruction cells against original Lua ELF")
