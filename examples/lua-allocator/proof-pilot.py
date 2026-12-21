"""Select the original Lua machine procedure without touching any loaded segment."""
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from struct import pack_into
import sys
from elftools.elf.elffile import ELFFile

orig = Path("lua.elf").read_bytes()
elf = ELFFile(BytesIO(orig))
s = elf.get_section_by_name(".symtab")
def addr(name):
    found = {x["st_value"] for x in (s.get_symbol_by_name(name) or [])}
    assert len(found) == 1, (name, found)
    return found.pop()
copy = bytearray(orig)
pack_into("<I", copy, 24, addr("luaM_free_"))
assert all(copy[x["p_offset"]:x["p_offset"]+x["p_filesz"]] == x.data()
           for x in elf.iter_segments() if x["p_type"] == "PT_LOAD")
Path("lua-selected.elf").write_bytes(copy)
print("original image digest:", sha256(orig).hexdigest())
print("lua_newstate callback, luaM_free_, free-list symbols:",
      *[hex(addr(n)) for n in ("l_alloc", "luaM_free_", "__malloc_free_list")])
