"""Replay the remaining development cases with measured, kernel-checked composition."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
from hashlib import sha256
from io import BytesIO
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from threading import Event, Thread
import time

from elftools.elf.elffile import ELFFile
import psutil

import build
from check import LOCKS
from layouts import EFFECTS, PROVIDERS, fixture, effect_source

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0,str(ROOT/'tools'))
import budget
from firmware import require
import lift
from realize import realize, modules
from probe import LOADS, STORES, MASK


def cohort():
    with (HERE/'speed-probes.csv').open() as f:
        missed = {(r['project'],r['symbol']) for r in csv.DictReader(f)}
    dev = (HERE/'dev.jsonl').read_bytes()
    require(sha256(dev).hexdigest()==LOCKS['dev'][1],'development manifest drift')
    cases = [r for r in map(json.loads,dev.splitlines())
             if (r['project'],r['symbol']) in missed]
    require(len(cases)==len(missed)==17 and len({x['symbol'] for x in cases})==17, 'cohort drift')
    return {x['symbol']:x for x in cases}


def validate(code,item,raw,provider):
    """Independent check of both emitted byte arrays against their RX segments."""
    def compare(binary,pcs,entry,cells):
        elf = ELFFile(BytesIO(binary))
        rx, = [s for s in elf.iter_segments() if s['p_type']=='PT_LOAD' and s['p_flags']==5]
        start, data = rx['p_vaddr'],rx.data()
        require(pcs==sorted(set(pcs)) and entry in pcs and elf['e_entry']==entry and
                len(cells)==4*len(pcs) and all(p%4==0 and start<=p and p+4<=start+len(data)
                and data[p-start:p-start+4]==cells[4*i:4*i+4] for i,p in enumerate(pcs)),
                'byte correspondence failed')
    def parse(text):
        return bytes(int(t,16) for t in re.findall(r'0x([a-f0-9]+)',text))
    m = re.search(r'def image : Sparse.Code where\s+entry := (0x\w+)\s+locations := \[(.*?)\]\s+text := \[(.*?)\]',code,re.S)
    require(m and int(m[1],0)==item['address'] and sha256(raw).hexdigest()==item['sha256'],'wrong caller')
    compare(raw,[int(p,0) for p in m[2].split(',')],item['address'],parse(m[3]))
    if provider:
        h = re.search(r'def image : Image where\s+base := (0x\w+)\s+entry := (0x\w+)\s+text := \[(.*?)\]',code,re.S)
        require(h and 'theorem provider_required ' in code and 'Caller.summary_correct linked' in code,
                'missing checked provider')
        start,cells = int(h[1],0),parse(h[3])
        compare(provider,list(range(start,start+len(cells),4)),int(h[2],0),cells)
    require(all('theorem '+n+' ' in code for n in ('checked','correspondence','domain_inhabited',
            'transform_correct','transform_loaded','transform_frame','witness_ok')), 'missing theorem')


def obligations(provider,effects):
    names = ['domain_inhabited','transform_correct','transform_loaded','transform_frame']
    if provider:
        names.append('provider_required')
    if effects:
        names.extend(['sample_inhabited','sample_effect'])
    return ['Program.'+n for n in names]


def audit(log,expected):
    allowed = {'propext','Classical.choice','Quot.sound'}
    seen = set()
    for name,deps in re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",log):
        used = {s.strip() for s in deps.split(',') if s.strip()}
        require(used<=allowed,'unexpected axioms for '+name+': '+str(used-allowed))
        seen.add(name)
    require(seen==set(expected),'incomplete generated theorem audit')


def generate(symbol,d,effects,linear):
    item = cohort()[symbol]
    raw = (build.OUT/item['project']/'images'/(symbol+'.elf')).read_bytes()
    require(sha256(raw).hexdigest()==item['sha256'],'ELF drift')
    provider = (d/'provider.elf').read_bytes() if symbol in PROVIDERS else None
    lift.prepared = True  # only the decoder proposal changes, validate still checks the bytes
    args,patches = fixture(symbol,raw,effects=effects)
    # Reject test fixtures that rely on loads/stores in the null page.
    # This probe hygiene check does not change the machine or the theorem.
    def visit(pc,ins,reg,mem):
        if ins.op in LOADS or ins.op in STORES:
            a,b,off = ins.args
            addr = (reg[b if ins.op in LOADS else a]+off)&MASK
            require(addr>=4096,f'low-page access in probe at {pc:#x}')
    entries=[]
    if '--post-callbacks' in sys.argv and symbol=='VP8GetCostLuma4':
        from firmware import Symbols
        entry,_=Symbols(ELFFile(BytesIO(provider))).select('dc_cost')
        entries.append(entry)
        patches.update(enumerate(entry.to_bytes(4,'little'),0x22108))
    code,stats = realize(raw,'Program',args,patches,provider,visit=visit,
                         paged=False if linear else None,entries=entries)
    validate(code,item,raw,provider)
    if effects:
        code = 'import RV2Lean.Observation\n'+code+effect_source(symbol)
    require(bool(stats['cuts'])==('Flow.blocked ' in code.split('def withoutProvider')[0]),
            'restriction classification mismatch')
    units = modules(code,'Program')
    for mod,src in units:
        if mod=='Program':
            src += ''.join('#print axioms '+n+'\n' for n in obligations(provider,effects))
        (d/(mod+'.lean')).write_text(src)
    stats.update(modules=[mod for mod,_ in units],source_bytes=len(code.encode()),
                 proof_sha256=sha256(code.encode()).hexdigest(),
                 patch_bytes=len(patches),args=args)
    (d/'proposal.json').write_text(json.dumps(stats,indent=2)+'\n')


def memory(process):
    try:
        group = [process,*process.children(recursive=True)]
    except psutil.Error:
        return 0
    kib = 0
    for child in group:
        try:
            kib += child.memory_info().rss//1024
        except psutil.Error:
            pass
    return kib


def run(item,root,lean,lean_path,seconds,effects,linear):
    symbol = item['symbol']
    d = root/symbol
    d.mkdir()
    stages = []
    start = time.monotonic()
    env = dict(os.environ,LEAN_PATH=str(d)+os.pathsep+lean_path,LEAN_NUM_THREADS='2')
    def stage(label,cmd):
        last,peak,integral = time.monotonic(),0,0
        def sample(pid):
            nonlocal last,peak,integral
            now = time.monotonic()
            if now-last < 0.05:
                return
            try:
                rss = memory(psutil.Process(pid))
            except psutil.Error:
                return
            peak,integral,last = max(peak,rss),integral+rss*(now-last),now
        result = budget.measure(cmd,d/(label+'.log'),seconds,env=env,sample=sample)
        stages.append(dict(project=item['project'],symbol=symbol,stage=label,**result,
                           tree_kib=peak,tree_kib_s=round(integral)))
        print(symbol,label,result,flush=True)
        (d/'stages.json').write_text(json.dumps(stages,indent=2)+'\n')
        return result['exit']==0
    success = True
    if symbol in PROVIDERS:
        replay = '--test-callbacks' in sys.argv
        source = HERE/('replay_providers.c' if replay else 'providers.c')
        if '--post-callbacks' in sys.argv:
            source = HERE/'post_providers.c'
        extra = ['-I'+str(build.SRC/'u8g2/csrc')] if replay else []
        if replay and PROVIDERS[symbol]=='u8g2_font_calc_vref_top':
            source = build.SRC/'u8g2/csrc/u8g2_font.c'
        success = stage('compile',['clang-19',*extra,'--target=riscv32-unknown-elf','-march=rv32im',
            '-mabi=ilp32','-Os','-ffreestanding','-fno-builtin','-ffunction-sections',
            '-fdata-sections','-c',source,'-o',d/'provider.o']) and stage('link',
            ['ld.lld-19','--no-relax','-m','elf32lriscv','-Ttext=0x80000','--gc-sections',
             *(['-u','dc_cost'] if symbol=='VP8GetCostLuma4' else []),
             '-e',PROVIDERS[symbol],d/'provider.o','-o',d/'provider.elf'])
    info = {}
    flags = (['--test-callbacks'] if '--test-callbacks' in sys.argv else []) + (['--effects'] if effects else []) + (['--linear'] if linear else [])
    if '--post-callbacks' in sys.argv: flags.append('--post-callbacks')
    if success and stage('generate',[sys.executable,__file__,*flags,'--generate',symbol,str(d)]):
        info = json.loads((d/'proposal.json').read_text())
        for mod in info['modules']:
            src = d/(mod+'.lean')
            label = {'ProgramImage':'image','ProgramCore':'summary'}.get(mod,
                     'witness' if len(info['modules'])>1 else 'lean')
            dest = [] if mod=='Program' else ['-o',src.with_suffix('.olean')]
            success = stage(label,[lean,'-j2','-s262144','-DwarningAsError=true','-R',d,*dest,src])
            if not success:
                break
    else:
        success = False
    if success:
        audit((d/(label+'.log')).read_text(),obligations(symbol in PROVIDERS,effects))
    row = dict(project=item['project'],symbol=symbol,sha256=item['sha256'],
               status=('linked' if symbol in PROVIDERS else 'closed') if success else 'failed',
               provider=PROVIDERS.get(symbol,''),elapsed_ms=round(1000*(time.monotonic()-start)),
               cpu_ms=sum(r['cpu_ms'] for r in stages),rss_kib=max(r['rss_kib'] for r in stages),
               tree_kib=max(r['tree_kib'] for r in stages),tree_kib_s=sum(r['tree_kib_s'] for r in stages),
               failure='' if success else stages[-1]['stage'])
    for k in ('provider_sha256','steps','pcs','fields','cuts','sites','calls','source_bytes','proof_sha256'):
        row[k] = info.get(k,'')
    if not success:
        row['proof_sha256'] = ''
    (d/'result.json').write_text(json.dumps(row,indent=2)+'\n')
    return row,stages


def write(path,rows):
    with path.open('w',newline='') as f:
        out = csv.DictWriter(f,list(rows[0]),lineterminator='\n')
        out.writeheader()
        out.writerows(rows)


def main():
    global cohort, fixture, PROVIDERS
    if '--test-callbacks' in sys.argv:
        import replay_layouts
        cohort, fixture, PROVIDERS = replay_layouts.cohort, replay_layouts.fixture, replay_layouts.PROVIDERS
    if '--post-callbacks' in sys.argv:
        import post_layouts
        cohort, fixture, PROVIDERS = post_layouts.cohort, post_layouts.fixture, post_layouts.PROVIDERS
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--post-callbacks',action='store_true',help='post-disclosure provider study on six-project cohort')
    p.add_argument('--test-callbacks',action='store_true',help='post-disclosure provider study on the original test split')
    p.add_argument('directory',type=Path)
    p.add_argument('--generate',help=argparse.SUPPRESS)
    p.add_argument('--effects',action='store_true',help='separate postcondition replay of the eleven callers')
    p.add_argument('--linear',action='store_true',help='ablate the paged store, retaining proof splitting')
    p.add_argument('--case',action='append',choices=cohort())
    p.add_argument('--jobs',type=int,default=2)
    p.add_argument('--seconds',type=int,default=1200,help='wall limit per stage')
    p.add_argument('--rebuild',action='store_true',help='rebuild the locked development inputs')
    args = p.parse_args()
    require(not (args.post_callbacks and (args.test_callbacks or args.effects or args.rebuild)),
            'use blind_build.py and a single callback mode')
    if args.generate:
        generate(args.generate,args.directory,args.effects,args.linear)
        return
    root = args.directory.resolve()
    require(args.jobs>0 and args.seconds>0 and not root.exists(),'need a fresh directory and positive budgets')
    cases = cohort()
    names = args.case or sorted(EFFECTS if args.effects else cases,key=lambda n:(n in PROVIDERS,n))
    require(len(set(names))==len(names),'duplicate case')
    require(not args.effects or set(names)<=EFFECTS.keys(),'no postcondition for this case')
    if args.rebuild:
        for k in sorted({cases[n]['project'] for n in names}):
            build.fetch(k)
            build.compile_lib(k)
            build.link(k,{n for n in names if cases[n]['project']==k})
    subprocess.run(['lake','build','RV2Lean.Observation','RV2Lean.Link','RV2Lean.Windows','RV2Lean.Counted'],cwd=ROOT,check=True)
    lean,lean_path = json.loads(subprocess.check_output(['lake','env',sys.executable,'-c',
        "import os,shutil,json;print(json.dumps([shutil.which('lean'),os.environ['LEAN_PATH']]))"],cwd=ROOT))
    root.mkdir(parents=True)
    start = time.monotonic()
    stop = Event()
    pool = dict(jobs=args.jobs,seconds=args.seconds,peak_kib=0,kib_s=0)
    def monitor():
        proc = psutil.Process()
        last = start
        while not stop.wait(.05):
            rss,now = memory(proc),time.monotonic()
            pool['peak_kib'] = max(pool['peak_kib'],rss)
            pool['kib_s'] += rss*(now-last)
            last = now
    thread = Thread(target=monitor,daemon=True)
    thread.start()
    try:
        with ThreadPoolExecutor(args.jobs) as workers:
            # Isolate the high-water AES table proof. Do not combine
            # its peak allocation with an unrelated Lean process.
            serial = [n for n in names if n=='mbedtls_ctr_drbg_update']
            jobs = [workers.submit(run,cases[n],root,lean,lean_path,args.seconds,args.effects,args.linear)
                    for n in names if n not in serial]
            results = [j.result() for j in jobs]
            results.extend(run(cases[n],root,lean,lean_path,args.seconds,args.effects,args.linear) for n in serial)
    finally:
        stop.set()
        thread.join()
    pool.update(elapsed_ms=round((time.monotonic()-start)*1000),kib_s=round(pool['kib_s']))
    write(root/'composition.csv',[r for r,_ in results])
    write(root/'composition-stages.csv',[r for _,ss in results for r in ss])
    (root/'composition-pool.json').write_text(json.dumps(pool,indent=2)+'\n')
    print(pool)
    if any(r['status']=='failed' for r,_ in results):
        raise SystemExit('some cases failed, see the stage logs')


if __name__=='__main__':
    main()
