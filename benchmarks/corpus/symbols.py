"""Validate and time only the symbol index on the frozen development images."""
from collections import defaultdict
from hashlib import sha256
import io
import json
import sys
from time import process_time
from elftools.elf.elffile import ELFFile
from elftools.elf.sections import SymbolTableSection
from check import HERE, manifests, require

sys.path.insert(0,str(HERE.parents[1]/"tools"))
from firmware import Symbols


def reference(elf):
    names, sizes, data = defaultdict(set), defaultdict(set), set()
    for section in elf.iter_sections():
        if isinstance(section,SymbolTableSection):
            for sym in section.iter_symbols():
                if sym["st_shndx"] == "SHN_UNDEF":
                    continue
                pc, size = sym["st_value"], sym["st_size"]
                if sym["st_info"]["type"] == "STT_FUNC":
                    names[sym.name].add((pc,size))
                    sizes[pc].add(size)
                else:
                    data.add(pc)
                    if size:
                        data.add(pc+size)
    return names,sizes,data


def indexed(elf):
    table = Symbols(elf)
    return table.names,table.sizes,table.data


def main():
    manifests()
    timings = [0.,0.]
    for i,x in enumerate(map(json.loads,(HERE/"dev.jsonl").read_text().splitlines()),1):
        path = HERE/"build"/x["project"]/"images"/(x["symbol"]+".elf")
        raw = path.read_bytes()
        require(sha256(raw).hexdigest()==x["sha256"],"ELF drift "+str(path))
        results = []
        for j,load in enumerate((reference,indexed)):
            elf = ELFFile(io.BytesIO(raw))
            before = process_time()
            results.append(load(elf))
            timings[j] += process_time()-before
        require(results[0]==results[1],"symbol index disagreement "+str(path))
    print(f"{i} matching indexes. CPU seconds for iter_symbols {timings[0]:.3f}, "
          f"for fixed-width records {timings[1]:.3f}.")


if __name__=="__main__":
    main()
