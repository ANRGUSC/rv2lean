#!/usr/bin/env python3
"""Lock 200 functions from five new projects before any lifting."""
import argparse
import hashlib
import json
import re

import blind_build
import build
import check
import fresh

PROJECTS = json.loads((build.HERE/"unseen-projects.json").read_text())
GENERATED = {
    "cbor": {"tinycbor-export.h": "#define CBOR_API\n#define CBOR_PRIVATE_API\n#define CBOR_INLINE_API static inline\n",
             "tinycbor-version.h": "#define TINYCBOR_VERSION_MAJOR 7\n#define TINYCBOR_VERSION_MINOR 1\n#define TINYCBOR_VERSION_PATCH 0\n"},
    "expat": {"expat_config.h": "#define BYTEORDER 1234\n#define XML_NS 1\n#define XML_DTD 1\n#define XML_GE 1\n"
                                "#define XML_CONTEXT_BYTES 1024\n#define XML_POOR_ENTROPY 1\n"},
    "lwip": {"lwipopts.h": "#define NO_SYS 1\n#define SYS_LIGHTWEIGHT_PROT 0\n#define LWIP_NETCONN 0\n#define LWIP_SOCKET 0\n"
                           "#define LWIP_IPV6 1\n#define LWIP_DNS 1\n#define LWIP_RAW 1\n#define LWIP_STATS 0\n#define MEM_ALIGNMENT 4\n",
             "arch/cc.h": "#include <stdlib.h>\n#define LWIP_NO_UNISTD_H 1\n#define LWIP_PLATFORM_DIAG(x)\n"
                          "#define LWIP_PLATFORM_ASSERT(x)\n#define LWIP_RAND() ((unsigned)rand())\n"},
}


def listed(text, name):
    """Return the C files of one automake variable."""
    body = re.search(rf"^{name} *= *\\\n((?:.*\\\n)*.*)",text,re.M)[1]
    return re.findall(r"[\w/]+\.c",body)


def sources(key, directory):
    for name,text in GENERATED.get(key,{}).items():
        path = directory/name
        path.parent.mkdir(parents=True,exist_ok=True)
        path.write_text(text)
    root, local = build.SRC/key, "-I"+str(directory)
    if key == "opus":
        lists = [("opus_sources.mk","OPUS_SOURCES"),("celt_sources.mk","CELT_SOURCES"),
                 ("silk_sources.mk","SILK_SOURCES"),("silk_sources.mk","SILK_SOURCES_FIXED")]
        paths = [root/p for f,n in lists for p in listed((root/f).read_text(),n)]
        flags = ["-DOPUS_BUILD","-DFIXED_POINT","-DDISABLE_FLOAT_API","-DVAR_ARRAYS",
                 "-Iinclude","-Icelt","-Isilk","-Isilk/fixed","-Isrc","-I."]
    else:
        pattern, flags = {
            "cbor": ("src/cbor*.c",["-Isrc",local]),
            "expat": ("expat/lib/xmlparse.c expat/lib/xmlrole.c expat/lib/xmltok.c expat/lib/xcs.c",["-Iexpat/lib",local]),
            "lwip": ("src/core/*.c src/core/ipv4/*.c src/core/ipv6/*.c",["-Isrc/include",local]),
            "monocypher": ("src/*.c src/optional/*.c",["-Isrc"]),
        }[key]
        paths = [p for g in pattern.split() for p in root.glob(g)
                 if p.name not in ("cborpretty_stdio.c","cbortojson.c")]
    return sorted(p.relative_to(root) for p in paths), flags


def sample():
    used = {p["repo"].lower() for p in [*build.PROJECTS.values(),*fresh.PROJECTS.values(),*blind_build.PROJECTS.values()]}
    repos = {p["repo"].lower() for p in PROJECTS.values()}
    check.require(len(repos) == len(PROJECTS) and not repos & used,"project overlap")
    def rank(r):
        return hashlib.sha256(f"rv2lean-unseen-v1/{r['project']}/{r['symbol']}".encode()).digest()
    seen = {k:set() for k in ("obj","symbol","code","sha256")}
    def add(r):
        for k in seen: seen[k].add(r[k])
    for name in ("dev","test","fresh","blind"):
        for line in (build.HERE/(name+".jsonl")).read_text().splitlines(): add(json.loads(line))
    buckets = [iter(sorted(json.loads((build.OUT/key/"images/linked.json").read_text()),key=rank)) for key in sorted(PROJECTS)]
    rows = []
    while len(rows) < 200:
        before = len(rows)
        for bucket in buckets:
            if len(rows) == 200: break
            for r in bucket:
                if all(r[k] not in seen[k] for k in seen):
                    add(r)
                    rows.append(r)
                    break
        check.require(len(rows) > before,"too few unique entries")
    return sorted(rows,key=rank)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true",help="create the manifest, refusing to overwrite")
    p.add_argument("--sample-only",action="store_true")
    a = p.parse_args()
    if not a.sample_only:
        for key in PROJECTS:
            build.fetch(key,PROJECTS)
            build.compile_lib(key,sources)
            build.link(key)
    data = "".join(json.dumps(r,sort_keys=True,separators=(",",":"))+"\n" for r in sample())
    path = build.HERE/"unseen.jsonl"
    if a.write:
        with path.open("x") as f: f.write(data)
    check.require(path.read_text() == data,"unseen sample drift")
    print(hashlib.sha256(data.encode()).hexdigest())


if __name__ == "__main__":
    main()
