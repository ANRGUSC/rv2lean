#!/bin/bash
# Own controls, one after the other. Scratch, not for merging. Arguments: names
lake build RV2Lean.ContractLeaf RV2Lean.ContractWitness CC2Lean contract-judge > "$ADHOC_OUT/build.txt" 2>&1 || { tail -20 "$ADHOC_OUT/build.txt"; exit 1; }
python3 - "$@" <<'P'
import json, os, subprocess as sp, sys, time
def run(cmd, out):
    t = time.time(); p = sp.Popen(cmd, stdout=open(out, 'w'), stderr=sp.STDOUT)
    _, s, u = os.wait4(p.pid, 0)
    return os.waitstatus_to_exitcode(s), round(time.time() - t, 1), u.ru_maxrss // 1024
for n in sys.argv[1:]:
    d, o = 'scratch/cases/' + n, '/tmp/o-' + n
    _, s, mb = run(['bin/rv2lean', 'prove-contract', d, '--elf', d + '/x.elf', '--out', o, '--limit', '300'], '/tmp/r-' + n)
    try: r = json.load(open(o + '/' + n + '.json'))
    except OSError: r = {'label': 'no row', 'cause': open('/tmp/r-' + n).read()[-300:]}
    j = ('none', 0, 0)
    if r['label'] in ('unconditional', 'conditional'): j = run([sys.executable, 'benchmarks/contracts/judge.py', d, d + '/x.elf', o], '/tmp/j-' + n)
    print("case", n, "label", r['label'], "seconds", r.get('seconds'), "mb", mb, "tables", (r.get('run') or {}).get('tables'), "judge", *j, flush=True)
    json.dump(r, open(os.environ['ADHOC_OUT'] + '/' + n + '.txt', 'w'), indent=1)
P
