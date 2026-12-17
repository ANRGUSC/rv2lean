"""Lock an outcome-independent project-disjoint sample before any lifting."""
import json
import hashlib
import argparse
import build, check, fresh

PROJECTS=json.loads((build.HERE/'blind-projects.json').read_text())
CONFIG={
 'webp': ('src/*/*.c', ['-I.','-Isrc','-DWEBP_DISABLE_SIMD']),
 'brotli': ('c/common/*.c c/enc/*.c c/dec/*.c',['-Ic','-Ic/include','-DBROTLI_BUILD_PORTABLE']),
 'fixmath': ('libfixmath/*.c',[]),
 'protobuf': ('protobuf-c/protobuf-c.c',['-I.']),
 'ogg': ('src/bitwise.c src/framing.c',['-Iinclude']),
 'toml': ('toml.c',[]),
}

def sources(key,d):
    pat,flags=CONFIG[key]
    if key=='ogg':
        (d/'ogg').mkdir(exist_ok=True)
        (d/'ogg/config_types.h').write_text('#include <stdint.h>\n'+''.join(
            f'typedef {s}int{n}_t ogg_{s}int{n}_t;\n' for s in ('','u') for n in (16,32,64)))
        flags=flags+['-I'+str(d)]
    return sorted(p.relative_to(build.SRC/key) for g in pat.split() for p in (build.SRC/key).glob(g)), flags

def sample():
    check.manifests()
    old={p['repo'].lower() for p in [*build.PROJECTS.values(),*fresh.PROJECTS.values()]}
    repos={p['repo'].lower() for p in PROJECTS.values()}
    check.require(len(repos)==len(PROJECTS) and not repos & old,'project overlap')
    def rank(r):
        return hashlib.sha256(f"rv2lean-blind-v1/{r['project']}/{r['symbol']}".encode()).digest()
    seen={k:set() for k in ('obj','symbol','code','sha256')}
    def add(r):
        for k in seen: seen[k].add(r[k])
    for name in ('dev','test','fresh'):
        for line in (build.HERE/(name+'.jsonl')).read_text().splitlines(): add(json.loads(line))
    buckets=[iter(sorted(json.loads((build.OUT/key/'images/linked.json').read_text()),key=rank)) for key in sorted(PROJECTS)]
    rows=[]
    while len(rows)<200:
        before=len(rows)
        for bucket in buckets:
            if len(rows)==200: break
            for r in bucket:
                if all(r[k] not in seen[k] for k in seen):
                    add(r)
                    rows.append(r)
                    break
        check.require(len(rows)>before,'too few unique entries')
    return sorted(rows,key=rank)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--write',action='store_true')
    p.add_argument('--sample-only',action='store_true')
    a=p.parse_args()
    if not a.sample_only:
        for k in PROJECTS:
            build.fetch(k,PROJECTS)
            build.compile_lib(k,sources)
            build.link(k)
    data=''.join(json.dumps(r,sort_keys=True,separators=(',',':'))+'\n' for r in sample())
    path=build.HERE/'blind.jsonl'
    if a.write:
        with path.open('x') as f: f.write(data)
    check.require(path.read_text()==data,'blind sample drift')
    print(hashlib.sha256(data.encode()).hexdigest())
