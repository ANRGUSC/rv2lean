"""Rebuild only the locked development images, leaving both manifests unchanged."""
from hashlib import sha256
import json

import build


def main():
    rows = [json.loads(line) for line in (build.HERE/"dev.jsonl").read_text().splitlines()]
    if len(rows)!=800 or len({x["sha256"] for x in rows})!=800:
        raise ValueError("unexpected development manifest")
    for key in sorted({x["project"] for x in rows}):
        keep = {x["symbol"]:x["sha256"] for x in rows if x["project"]==key}
        build.fetch(key)
        build.compile_lib(key)
        folder = build.OUT/key
        candidates = folder/"candidates.json"
        full = candidates.read_bytes()
        try:
            subset = [r for r in json.loads(full) if r[1] in keep]
            if {r[1] for r in subset}!=keep.keys():
                raise ValueError(f"missing development candidates for {key}")
            candidates.write_text(json.dumps(subset))
            build.link(key)
        finally:
            candidates.write_bytes(full)
        for symbol,digest in keep.items():
            if sha256((folder/"images"/(symbol+".elf")).read_bytes()).hexdigest()!=digest:
                raise ValueError(f"ELF mismatch for {key}/{symbol}")


if __name__=="__main__":
    main()
