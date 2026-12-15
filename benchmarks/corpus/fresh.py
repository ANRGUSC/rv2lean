"""Create a second project-disjoint sample without consulting RV2Lean."""
from hashlib import sha256
import argparse
import json
import build

PROJECTS = {
    "parson": dict(repo="kgabis/parson",revision="ec53fb6528b45811df9db0db22cab96a94a96a11"),
    "yyjson": dict(repo="ibireme/yyjson",revision="4507a7213c932ad566f2275006159d4bf0d2b3b7"),
    "miniz": dict(repo="richgel999/miniz",revision="347653fb1b4dec254f71cebe3b6ca40fdaeab458"),
    "mpack": dict(repo="ludocode/mpack",revision="9eacca4d31271f46b2593bf48947dd0776d5e5d2"),
    "libtomcrypt": dict(repo="libtom/libtomcrypt",revision="ed2117ddac95aea97dba1070aacc0a51108d9d37"),
}


def sources(key, directory):
    if key == "miniz":
        (directory/"miniz_export.h").write_text("#define MINIZ_EXPORT\n")
    config = {
        "parson": ("parson.c", []),
        "yyjson": ("src/yyjson.c", ["-DYYJSON_DISABLE_FILE=1"]),
        "miniz": ("miniz*.c", ["-I"+str(directory),"-DMINIZ_NO_STDIO","-DMINIZ_NO_TIME"]),
        "mpack": ("src/mpack/*.c", ["-DMPACK_STDIO=0"]),
        "libtomcrypt": ("src/ciphers/*.c src/modes/**/*.c src/stream/**/*.c src/misc/zeromem.c "
                        "src/misc/burn_stack.c src/misc/mem_neq.c src/misc/base*/*.c",
                        ["-Isrc/headers","-DLTC_NO_TEST","-DLTC_NO_FILE","-DARGTYPE=4"]),
    }
    patterns, flags = config[key]
    root = build.SRC/key
    return sorted(p.relative_to(root) for pattern in patterns.split() for p in root.glob(pattern)), flags


def sample():
    def order(r):
        return sha256(f"rv2lean-fresh-v1/{r['project']}/{r['symbol']}".encode()).digest()
    seen = {k:set() for k in ("symbol","obj","code","sha256")}
    for split in ("dev","test"):
        for line in (build.HERE/(split+".jsonl")).read_text().splitlines():
            row = json.loads(line)
            for k in seen:
                seen[k].add(row[k])
    buckets = [iter(sorted(json.loads((build.OUT/key/"images/linked.json").read_text()),key=order))
               for key in sorted(PROJECTS)]
    rows = []
    while len(rows)<200:
        n = len(rows)
        for bucket in buckets:
            if len(rows)==200:
                break
            for row in bucket:
                if any(row[k] in seen[k] for k in seen):
                    continue
                for k in seen:
                    seen[k].add(row[k])
                rows.append(row)
                break
        if n==len(rows):
            raise ValueError(f"Only {n} eligible functions")
    return sorted(rows,key=order)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--write",action="store_true")
    parser.add_argument("--sample-only",action="store_true")
    opts = parser.parse_args()
    if not opts.sample_only:
        for key in PROJECTS:
            build.fetch(key, PROJECTS)
            build.compile_lib(key, sources)
            build.link(key)
    data = "".join(json.dumps(row,sort_keys=True,separators=(",",":"))+"\n" for row in sample())
    path = build.HERE/"fresh.jsonl"
    if opts.write:
        with path.open("x") as out:
            out.write(data)
    if path.read_text()!=data:
        raise ValueError("Fresh sample drift")
    print(sha256(data.encode()).hexdigest())
