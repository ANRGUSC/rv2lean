"""Export machine bytes locally and cross-check generated Lean images against ELFs."""
from collections import Counter
from hashlib import sha256
import argparse
import io
import json
import re

from elftools.elf.elffile import ELFFile
from check import HERE, manifests, require

OUT = HERE/"build"


def inspect(row, runs):
    key = row["project"] + "/" + row["symbol"]
    path = OUT/row["project"]/"images"/(row["symbol"]+".elf")
    raw = path.read_bytes()
    require(sha256(raw).hexdigest()==row["sha256"], f"ELF mismatch for {key}")
    address, size = row["address"], row["bytes"]
    elf = ELFFile(io.BytesIO(raw))
    seg, = [s for s in elf.iter_segments() if s["p_type"]=="PT_LOAD" and s["p_flags"]==5
            and s["p_vaddr"]<=address and address+size<=s["p_vaddr"]+s["p_filesz"]]
    offset = address - seg["p_vaddr"]
    body = seg.data()[offset:offset+size]
    require(sha256(body).hexdigest()==row["code"], f"entry mismatch for {key}")
    for folder,scores,counts in runs:
        status, detail = scores[key]
        if status not in {"total","guarded","state"}:
            continue
        stem = folder/("Case"+row["sha256"][:16])
        report = json.loads(stem.with_suffix(".json").read_text())
        code = stem.with_suffix(".lean").read_text()
        match = re.search(r"def image : Image where\s+base := (0x\w+)\s+entry := (0x\w+)\s+text := \[(.*?)\]",code,re.S)
        require(match is not None and "theorem correspondence " in code, f"missing theorem or image for {key}")
        low,entry = (int(match[i],16) for i in (1,2))
        cells = bytes(int(b,16) for b in re.findall(r"0x([0-9a-f]{2})",match[3]))
        start = low-seg["p_vaddr"]
        span = report["selection"]
        require(report["sha256"]==row["sha256"] and low==int(span["start"],16)
                and low+len(cells)==int(span["end"],16) and entry==address
                and 0<=start<=offset and offset+size<=start+len(cells)
                and seg.data()[start:start+len(cells)]==cells, f"Lean byte mismatch for {key}")
        if status=="total" and detail in ("inputs", "fields"):
            require("theorem domain_inhabited " in code and "theorem transform_correct " in code,
                    f"missing input-domain theorem for {key}")
        counts["matched"] += 1
        if len(cells)>size:
            counts["expanded"] += 1
            if status=="total":
                counts["expanded_total"] += 1
    return dict(row,entry_hex=body.hex())


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("split",choices=["dev","test"])
    parser.add_argument("--audit",action="store_true",help="also match both local runs to the ELFs")
    args = parser.parse_args()
    ids = manifests()[args.split]
    runs = []
    if args.audit:
        for label in ("base","candidate"):
            folder = OUT/(args.split+"-"+label)
            scores = json.loads((folder/"scores.json").read_text())
            require(set(scores)=={p+"/"+s for p,s in ids},"score keys differ")
            runs.append((folder,scores,Counter()))
    rows = [inspect(json.loads(line),runs) for line in (HERE/(args.split+".jsonl")).read_text().splitlines()]
    dest = OUT/(args.split+"-bytes.jsonl")
    dest.write_text("".join(json.dumps(row,sort_keys=True)+"\n" for row in rows))
    print(len(rows),dest)
    for folder,_,counts in runs:
        print(folder.name, dict(counts))


if __name__=="__main__":
    main()
