#!/bin/bash
# Run after dispatch.py rebuilt the pinned development cases.
set -euo pipefail
cd "$(dirname "$0")/../.."
d=benchmarks/corpus
python3 - <<'PY'
from pathlib import Path
from hashlib import sha256
from elftools.elf.elffile import ELFFile
import json, struct
d=Path('benchmarks/corpus')
row,=[x for x in map(json.loads,open(d/'dev.jsonl')) if x['symbol']=='ZSTD_DCtx_getParameter']
path=d/'build/zstd/images/ZSTD_DCtx_getParameter.elf'
assert sha256(path.read_bytes()).hexdigest()==row['sha256']
stem=d/'build/dev-tables'/('Case'+row['sha256'][:16])
assert 'ELF SHA-256 '+row['sha256'] in stem.with_suffix('.lean').read_text()
with path.open('rb') as f:
    slot=0x210fc
    seg,=[s for s in ELFFile(f).iter_segments() if s['p_type']=='PT_LOAD' and
          s['p_vaddr']<=slot and slot+24<=s['p_vaddr']+s['p_filesz']]
    assert struct.unpack_from('<6I',seg.data(),slot-seg['p_vaddr'])==(
        0x20030,0x200e4,0x200d4,0x200dc,0x200cc,0x200ec)
(d/'build/Parameters.lean').write_text(stem.with_suffix('.lean').read_text()+
                                       (d/'Parameters.lean.in').read_text())
PY
lake env lean -DwarningAsError=true "$d/build/Parameters.lean"
