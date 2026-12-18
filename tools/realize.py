"""Untrusted data-layout and call-site discovery for checked RV32IM composition.

The probe is only a source of proposals. Caller branches, targets, byte
decoding, provider contracts and domain inhabitation are checked in Lean.
"""
from collections import Counter, defaultdict
from hashlib import sha256
from io import BytesIO
import re
from types import SimpleNamespace

from elftools.elf.elffile import ELFFile
import lift
from compose import component
from fast import decode
from firmware import require
from inputs import explored, windowed
from probe import MASK, SIZE, LOADS, search
from sparse import loaded_theorem


def image(raw):
    elf = ELFFile(BytesIO(raw))
    require(elf.elfclass == 32 and elf.little_endian and elf['e_machine'] == 'EM_RISCV'
            and elf['e_type'] == 'ET_EXEC' and elf['e_flags'] == 0, 'need RV32IM ELF')
    loads = [s for s in elf.iter_segments() if s['p_type'] == 'PT_LOAD']
    text = [s for s in loads if s['p_flags'] & 1]
    require(len(text) == 1 and text[0]['p_flags'] == 5, 'need one RX segment')
    rx = text[0]
    base, entry, data = rx['p_vaddr'], elf['e_entry'], rx.data()
    require(0 < base <= entry < base+len(data) <= 2**32 and
            base % 4 == entry % 4 == len(data) % 4 == 0 and
            len(data) == rx['p_memsz'] == rx['p_filesz'], 'invalid RX segment')
    # Seed initialized data as *proposed* input RAM. Retain only bytes
    # actually read in the witness. The theorem uses observed RAM.
    initial = {}
    for s in loads:
        if not s['p_flags'] & 1:
            initial.update((s['p_vaddr']+i,b) for i,b in enumerate(s.data()) if b)
    return (base,entry,rx['p_offset'],data),initial


def propose(span, args, patches, other=None, *, visit=None, limit=200000):
    """Follow actual JALR effective destinations within the supplied RX spans."""
    require(len(args) == 8 and all(0 < n <= MASK for n in args), 'need eight nonzero ABI words')
    pcs, ops, refused = [], [], {}
    for start,_,_,data in [span]+([other] if other else []):
        for i in range(0,len(data),4):
            pc = start+i
            ins = decode(int.from_bytes(data[i:i+4],'little'))
            if not ins or ins[0] in ('fence','ebreak','ecall'):
                refused[pc] = 'unsupported instruction'
            pcs.append(pc)
            ops.append(lift.Insn(*ins) if ins else None)
    index = {pc:i for i,pc in enumerate(pcs)}
    require(len(index)==len(pcs), 'overlapping executable images')
    graph = SimpleNamespace(pc=pcs, ops=ops, index=index, entry=index[span[1]],
                            refused=refused, indirect={i:range(len(pcs)) for i,ins in
                            enumerate(ops) if ins and ins.op=='jalr'})
    samples, incoming = defaultdict(list), defaultdict(list)
    trace, reads = [], set()
    def observe(pc,ins,reg,mem):
        if visit:
            visit(pc,ins,reg,mem)
        if len(samples[pc])<128:
            incoming[pc].append(trace[-1] if trace else None)
            samples[pc].append(tuple(reg))
        trace.append(pc)
        if ins.op in LOADS:
            _,rs,off = ins.args
            p = (reg[rs]+off)&MASK
            n = LOADS[ins.op]
            if n==4 and all(j not in mem for j in range(p,p+n)):
                reads.add(p)
            else:
                reads.update(j for j in range(p,p+n) if j not in mem)
    stops = Counter()
    plan = search(graph,tuple(args),0,patches,limit,record=True,stops=stops,visit=observe,
                  field_limit=SIZE,literal_fields=True)
    if not plan:
        raise ValueError(', '.join(f'{reason} at {pc:#x}' for reason,pc in stops))
    plan['fields'] = list(map(hex,sorted(reads)))
    plan['trace'] = trace
    return plan, samples, incoming


def refinement(span, pcs, trace):
    """Propose stack specializations and remove only unobserved branch edges.

    An induced subgraph on visited PCs can introduce cycles via shared
    destinations. Recheck both arms, emitting an explicit refusal on each
    removed edge. A bad call-depth estimate can only reject a witness.
    """
    kept,edges = set(pcs),set(zip(trace,trace[1:]))
    ops = {}
    cuts = set()
    for pc in pcs:
        offset = pc-span[0]
        op,args = decode(int.from_bytes(span[3][offset:offset+4],'little'))
        ops[pc] = op,args
        if op in lift.BRANCH:
            cuts.update((pc,t) for t in (pc+4,pc+args[2]) if t in kept and (pc,t) not in edges)
    stack = [span[1]]
    active = Counter(stack)
    depth = 0
    for pc,dest in zip(trace,trace[1:]):
        if pc not in ops:
            continue
        op,args = ops[pc]
        if op in ('jal','jalr') and args[0]==1 and dest in kept:
            depth = max(depth,active[dest])
            stack.append(dest)
            active[dest] += 1
        elif op=='jalr' and args==(0,1,0) and len(stack)>1:
            active[stack.pop()] -= 1
    return dict(reentries=depth,_cut_edges=cuts)


def alternate_returns(spans, trace):
    """Propose checked t0 returns only when all visits close a nested x5 call."""
    stack = []
    confirmed, rejected = set(), set()
    for pc, dest in zip(trace, trace[1:]):
        for start, _, _, data in spans:
            if start <= pc < start + len(data):
                at = pc - start
                ins = decode(int.from_bytes(data[at:at+4], "little"))
                break
        else:
            continue
        if not ins:
            continue
        op, args = ins
        if op in ("jal", "jalr") and args[0] in (1, 5):
            stack.append((args[0], pc + 4))
        elif op == "jalr" and args in ((0, 1, 0), (0, 5, 0)):
            matches = bool(stack) and stack[-1] == (args[1], dest)
            if args[1] == 5:
                (confirmed if matches else rejected).add(pc)
            if matches:
                stack.pop()
            elif args[1] == 1:
                # Unmodeled link manipulation cannot justify later suggestions.
                stack.clear()
    return confirmed - rejected


def realize(raw, name, args, patches, helper=None, *, paged=None, entries=(), **kwargs):
    require(re.fullmatch(r'[A-Z][A-Za-z0-9_]*',name), 'need a Lean namespace')
    span,initial = image(raw)
    other = None
    require(all(isinstance(p,int) and 0<=p<SIZE and isinstance(x,int) and 0<=x<256
                for p,x in patches.items()), 'bad byte patch')
    if helper is not None:
        other,data = image(helper)
        initial.update(data)
    plan,samples,incoming = propose(span,args,{**initial,**patches},other,**kwargs)
    alternates = alternate_returns([span] + ([other] if other else []), plan['trace'])
    sites,targets = set(),defaultdict(set)
    bindings = {}
    providers = {other[1],*entries} if other else set()
    require(not entries or other is not None,'additional entries need a provider')
    for site,dest in plan['transfers']:
        if int(site,0) in alternates:
            continue
        if int(dest,0) in providers:
            require(bindings.setdefault(int(site,0),int(dest,0))==int(dest,0),
                    'varying provider entry at the same site')
            sites.add(int(site,0))
        else:
            targets[site].add(dest)
    require(bool(sites)==bool(helper), 'no executed provider call')
    require(providers==set(bindings.values()),'unused provider entry')
    require(not sites.intersection(int(x,0) for x in targets), 'mixed internal and external targets')
    pcs = [p for p in plan['visited'] if span[0] <= p < span[0]+len(span[3])]
    if paged is None:
        paged = plan['steps'] > 4096
    report = dict(paged=paged,sparse=True,expanded=True,refine=True,_samples=samples,_incoming=incoming,
                  discovered_pcs=pcs,indirect={s:sorted(t) for s,t in targets.items()},
                  external_sites=sorted(sites),alternate_returns=sorted(alternates),refused={},_executed=pcs)
    def emit():
        return lift.generate(raw,'Caller' if helper else name,report=report,selection=span,auto=True)
    saved = report.copy()
    try:
        caller = emit()
    except ValueError as error:
        if not any(hint in str(error) for hint in
                   ('inner exits','irreducible','external or recursive call')):
            raise
        report = saved
        report.update(refinement(span,pcs,plan['trace']))
        caller = emit()
    if helper:
        if entries:
            from provider_bank import render
            provider=render(helper,other,bindings)
        else:
            provider,_ = component(helper,other[1],'Provider',False,forward=True)
        require(set(map(hex,sites))==set(report['flow']['callbacks']), 'unresolved site')
        caller = compose(caller,provider,plan,name,multiple=bool(entries))
    else:
        expose = windowed if len(plan['fields'])>256 else explored
        caller = loaded_theorem(expose(caller,name,plan),name,
                                'descriptors' if plan['fields'] else 'inputs')
    if paged:
        caller = "import RV2Lean.Paged\n" + caller
    if len(pcs)>512:
        caller = re.sub(r"maxRecDepth (8192|32768)\b","maxRecDepth 65536",caller)
        caller = re.sub(r"maxHeartbeats 4000000\b","maxHeartbeats 160000000",caller)
    stats = dict(steps=plan['steps'],pcs=len(pcs),fields=len(plan['fields']),
                 cuts=len(report['flow']['blocked']),sites=len(sites),
                 calls=sum(pc in sites for pc in plan['trace']),
                 transfers=plan['transfers'],sha256=sha256(raw).hexdigest(),
                 provider_sha256=sha256(helper).hexdigest() if helper else '')
    return caller,stats


def compose(caller,provider,plan,name,*,multiple=False):
    attach=(".attachMany image Provider.image (by decide +kernel) Provider.resolve" if multiple else
            ".attach image Provider.image (by decide +kernel) (by decide) Provider.contract")
    site="site" if multiple else "_"
    destination="(linked.callback site).entry" if multiple else "Provider.image.entry"
    aligned="(linked.callback site).aligned" if multiple else "by decide"
    src = f"""import RV2Lean.Link
import RV2Lean.Counted
open Machine.RiscV RV2Lean
namespace {name}
""" + re.sub(r'^import .*\n','',caller,flags=re.M) + provider + f"""
set_option maxRecDepth 32768
set_option maxHeartbeats 40000000

def image := Caller.image
def linked : Sparse.Linked image :=
  {attach}
def structured := Caller.structured linked
def layoutCheck : Flow.Layout.Cert structured := Caller.layoutCheck linked
def accepts (l : Flow.Layout) := layoutCheck.accepts l
theorem structured_sound : Flow.Sound linked.tick image.entry 0 0 structured :=
  Caller.structured_sound linked
def summary := Caller.summary linked
theorem summary_correct (l : Flow.Layout) (ok : accepts l = true) (v : Flow.Values)
    (h : l.Entry v) :
    Total linked.tick (v.atPC image.entry) ((summary l ok v h).get 10)
      (summary l ok v h).ram (summary l ok v h).log :=
  Caller.summary_correct linked l ok v h
"""
    end = f"end {name}\n"
    suffix = explored(end,name,plan).removesuffix(end).replace('Total (machine image)','Total linked.tick')
    pre = 'entryConditions v' if plan['fields'] else 'entryConditions v.regs v.ram.length'
    layout = ('witnessMemory.layout fieldAddresses witnessRegs 1048576' if plan['fields']
              else 'Flow.Layout.inputs witnessRegs 1048576')
    return src + suffix + f"""
/-- Remove the contract while retaining the same destination. -/
def withoutProvider : Sparse.Linked image := {{ linked with
  callback := fun {site} => ⟨{destination}, {aligned},
    ⟨fun _ => Flow.blocked {destination},
      fun _ _ => Flow.Sound.blocked,fun _ => Flow.Layout.Cert.blocked _⟩⟩ }}

theorem provider_required : Caller.accepts withoutProvider ({layout}) = false := by
  decide +kernel

theorem transform_loaded (rom : Image) (loaded : Sparse.Loaded image rom)
    (v : Flow.Values) (h : {pre}) :
    Total (Sparse.overlay Provider.image (machine rom)) (v.atPC image.entry)
      ((transform v h).get 10) (transform v h).ram (transform v h).log :=
  loaded.overlay_total (transform_correct v h)

{end}"""


def modules(code,name):
    """Check large images, summaries and inhabitation in separate Lean processes."""
    if len(code)<300000 or 'namespace Caller\n' in code:
        return [(name,code)]
    marker = 'namespace '+name+'\n'
    body = code.index('\n\n',code.index('theorem correspondence '))+2
    witness = code.index('def witnessRegs ')
    def header(dep):
        return f"""import {name}{dep}
open Machine.RiscV RV2Lean
{marker}set_option maxRecDepth 65536
set_option maxHeartbeats 160000000

"""
    end = f'end {name}\n'
    return [(name+'Image',code[:body]+end),
            (name+'Core',header('Image')+code[body:witness]+end),
            (name,header('Core')+code[witness:])]


def main():
    import argparse
    import json
    import os
    from pathlib import Path
    import subprocess
    from tempfile import TemporaryDirectory

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('caller',type=Path)
    parser.add_argument('output',type=Path)
    parser.add_argument('--provider',type=Path,help='single callback ELF at its linked address')
    parser.add_argument('--provider-entry',action='append',default=[],type=lambda x:int(x,0),
                        help='additional executed function entry in the same provider ELF')
    parser.add_argument('--args',nargs=8,type=lambda x:int(x,0),required=True,metavar='WORD')
    parser.add_argument('--word',action='append',default=[],metavar='ADDRESS=VALUE')
    parser.add_argument('--steps',type=int,default=200000,help='untrusted search only')
    args = parser.parse_args()
    dest = args.output.resolve()
    require(dest.suffix=='.lean' and dest!=args.caller.resolve() and
            (not args.provider or dest!=args.provider.resolve()),'need distinct Lean output')
    patches = {}
    for field in args.word:
        addr,value = (int(x,0) for x in field.split('='))
        for i,b in enumerate(value.to_bytes(4,'little')):
            require(addr+i not in patches,'overlapping input words')
            patches[addr+i] = b
    subprocess.run(['lake','build','RV2Lean.Counted','RV2Lean.Windows','RV2Lean.Link'],
                   cwd=lift.ROOT,check=True)
    lean,path = json.loads(subprocess.check_output(['lake','env','python3','-c',
        "import os,shutil,json;print(json.dumps([shutil.which('lean'),os.environ['LEAN_PATH']]))"],
        cwd=lift.ROOT))
    with TemporaryDirectory(dir=lift.ROOT) as folder:
        lift.prepared = (lean,folder)
        helper = args.provider.read_bytes() if args.provider else None
        code,info = realize(args.caller.read_bytes(),dest.stem,args.args,patches,helper,limit=args.steps,entries=args.provider_entry)
        for mod,text in modules(code,dest.stem):
            src = Path(folder)/(mod+'.lean')
            src.write_text(text)
            flags = [] if mod==dest.stem else ['-o',src.with_suffix('.olean')]
            subprocess.run([lean,'-DwarningAsError=true','-s262144','-R',folder,*flags,src],
                           cwd=lift.ROOT,env={**os.environ,'LEAN_PATH':folder+os.pathsep+path},check=True)
        dest.parent.mkdir(parents=True,exist_ok=True)
        dest.write_text(code)
    print('Checked linked system' if helper else 'Checked original image',json.dumps(info))


if __name__=='__main__':
    main()
