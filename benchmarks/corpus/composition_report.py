"""Produce the resource tables from raw ledgers and compare serialized runs."""
import argparse
import csv
import json
from pathlib import Path
import sys

from check import HERE, require

GIB = 1024**2  # KiB per GiB


def rows(path):
    with path.open() as f:
        return list(csv.DictReader(f))


def combine(directories):
    """Export the two arms retaining each stage and pairing information."""
    out = []
    for name,d in zip(('linear','paged'),directories,strict=True):
        case, = rows(d/'composition.csv')
        pool = json.loads((d/'composition-pool.json').read_text())
        require(pool['jobs']==1 and case['status']=='closed','expected a serial success')
        for step in rows(d/'composition-stages.csv'):
            out.append(dict(variant=name,**step,sha256=case['sha256'],steps=case['steps'],
                            cuts=case['cuts'],proof_sha256=case['proof_sha256'],
                            case_ms=case['elapsed_ms'],source_bytes=case['source_bytes']))
    writer = csv.DictWriter(sys.stdout,list(out[0]),lineterminator='\n')
    writer.writeheader()
    writer.writerows(out)


def totals(group):
    def total(k):
        return sum(int(r[k]) for r in group)
    rss = max(int(r['rss_kib']) for r in group)
    return (f"{len(group)} | {total('elapsed_ms')/1000:.3f} | {total('cpu_ms')/1000:.3f} | "
            f"{rss/GIB:.3f} | {total('source_bytes')/1024:,.1f}")


def tables():
    cases = rows(HERE/'composition.csv')
    closed = [r for r in cases if r['status']=='closed']
    linked = [r for r in cases if r['status']=='linked']
    require(len(closed)==7 and len(linked)==10 and len(cases)==17,'incomplete cohort')
    lines = ['| Campaign | Workers | Pool s | CPU s | Peak process GiB | Peak pool GiB | Pool GiB·s |',
             '|---|---:|---:|---:|---:|---:|---:|']
    for label,suffix in [('Pilot (one failure)','-pilot'),('Main',''),('Callback effects','-effects')]:
        name = 'composition'+suffix
        rs = rows(HERE/(name+'.csv'))
        pool = json.loads((HERE/(name+'-pool.json')).read_text())
        cpu = sum(int(r['cpu_ms']) for r in rs)/1000
        peak = max(int(r['rss_kib']) for r in rs)/GIB
        lines.append(f"| {label} | {pool['jobs']} | {pool['elapsed_ms']/1000:.3f} | {cpu:.3f} | "
                     f"{peak:.3f} | {pool['peak_kib']/GIB:.3f} | {pool['kib_s']/GIB:,.1f} |")
    lines.extend(['','| Main replay | Cases | Sum of case wall s | CPU s | Peak process GiB | Lean KiB |',
                  '|---|---:|---:|---:|---:|---:|'])
    for name,rs in [('Original ELF',closed),('Caller with provider',linked),('Both groups',cases)]:
        lines.append(f'| {name} | {totals(rs)} |')
    lines.extend(['','| Function | Program | Probe steps | Refusals | Wall s | CPU s | Peak process GiB | Lean KiB |',
                  '|---|---|---:|---:|---:|---:|---:|---:|'])
    for r in cases:
        lines.append(f"| `{r['symbol']}` | {r['status']} | {int(r['steps']):,} | {r['cuts']} | "
                     f"{int(r['elapsed_ms'])/1000:.3f} | {int(r['cpu_ms'])/1000:.3f} | "
                     f"{int(r['rss_kib'])/GIB:.3f} | {int(r['source_bytes'])/1024:,.1f} |")
    return '\n'.join(lines)


def ablation():
    steps = rows(HERE/'composition-ablation.csv')
    case, = [r for r in rows(HERE/'composition.csv') if r['symbol']=='lv_textarea_del_char_forward']
    require(len(steps)==8 and all(r['exit']=='0' and r['timeout']=='False' and
            all(r[k]==case[k] for k in ('sha256','symbol','steps','cuts','project')) for r in steps),
            'different programs, proposals or failed stages')
    lines = ['| Forwarding | Total wall s | Total CPU s | Witness wall s | Witness CPU s | Witness peak GiB |',
             '|---|---:|---:|---:|---:|---:|']
    for name in ('linear','paged'):
        group = [r for r in steps if r['variant']==name]
        require([r['stage'] for r in group]==['generate','image','summary','witness'],'missing stage')
        w = group[-1]
        require(all(r['proof_sha256']==w['proof_sha256'] and r['case_ms']==w['case_ms'] for r in group)
                and (w['proof_sha256']==case['proof_sha256'])==(name=='paged'),'wrong digest')
        cpu = sum(int(r['cpu_ms']) for r in group)
        lines.append(f"| {name} | {int(w['case_ms'])/1000:.3f} | {cpu/1000:.3f} | "
                     f"{int(w['wall_ms'])/1000:.3f} | {int(w['cpu_ms'])/1000:.3f} | "
                     f"{int(w['rss_kib'])/GIB:.3f} |")
    return '\n'.join(lines)


def compare(main,effects,heap):
    """Ignore resource variation, check the inputs, proof text and coverage class."""
    keys = ('project','symbol','status','sha256','provider','provider_sha256','proof_sha256',
            'source_bytes','steps','pcs','fields','cuts','sites','calls')
    def normalized(path):
        return sorted(tuple(r[k] for k in keys) for r in rows(path))
    for out,suffix in [(main,''),(effects,'-effects')]:
        require(normalized(out/'composition.csv')==normalized(HERE/('composition'+suffix+'.csv')),
                'proposal, ELF or proof drift in '+str(out))
    def init(path):
        data = json.loads((path/'heap.json').read_text())
        return {k:v for k,v in data.items() if k not in ('elapsed_ms','cpu_ms','rss_kib')}
    require(init(heap)==init(HERE),'initializer drift')
    print('Matched all 17 proposals, 11 callback effects and the separate initializer.')


def check_auxiliary():
    init = json.loads((HERE/'heap.json').read_text())
    stages = rows(HERE/'heap-stages.csv')
    require([s['stage'] for s in stages]==['compile','link','generate','lean'] and
            all(s['exit']=='0' and s['timeout']=='False' for s in stages) and
            init['metadata_words']==338 and not init['fields'] and
            init['cpu_ms']==sum(int(s['cpu_ms']) for s in stages) and
            init['rss_kib']==max(int(s['rss_kib']) for s in stages),'initializer ledger drift')
    pair = json.loads((HERE/'shared-effect.json').read_text())
    record, = [r for r in rows(HERE/'composition-effects.csv') if r['symbol']==pair['symbol']]
    witness, = [r for r in rows(HERE/'composition-effects-stages.csv')
                if r['symbol']==pair['symbol'] and r['stage']=='witness']
    require(record['sha256']==pair['sha256'] and record['proof_sha256']==pair['source_sha256']
            and all(str(v)==witness[k] for k,v in pair['separate'].items()) and
            pair['separate_module_sha256']!=pair['joint_module_sha256'] and
            pair['joint']['exit']==0 and not pair['joint']['timeout'],'unmatched sharing study')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    mode = p.add_mutually_exclusive_group()
    mode.add_argument('--combine',type=Path,nargs=2,metavar=('LINEAR','PAGED'))
    mode.add_argument('--check',action='store_true')
    mode.add_argument('--compare',type=Path,nargs=3,metavar=('MAIN','EFFECTS','HEAP'))
    args = p.parse_args()
    if args.compare:
        compare(*args.compare)
        return
    if args.combine:
        combine(args.combine)
        return
    if args.check:
        check_auxiliary()
    for block in (tables(),ablation()):
        if args.check:
            require(block in (HERE/'COMPOSITION.md').read_text(),'stale composition tables')
        else:
            print(block+'\n')


if __name__=='__main__':
    main()
