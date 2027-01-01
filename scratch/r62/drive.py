"""Own attack runs for the review of pull request 62 (diagnosis only). drive.py OUT [base]"""
import json, os, pathlib, re, shutil, subprocess as sp, sys
HERE = pathlib.Path(__file__).resolve().parent; ROOT = HERE.parents[1]
sys.path[:0] = [str(ROOT / 'benchmarks/contracts'), str(ROOT / 'tools')]
import contract as prover, judge as J
O = pathlib.Path(sys.argv[1]).resolve(); BASE = len(sys.argv) > 2
def say(*a): print(*a, flush=True)
sp.run(['bash', HERE / 'build.sh', O], check=True)
def make(key, name, post, pre='n.toNat < 256'):
    d = O / key; d.mkdir()
    (d / 'contract.json').write_text(json.dumps({'id': name, 'params': [{'name': 'n', 'kind': 'u8'}], 'returns': 'u32'}))
    (d / 'Contract.lean').write_text(f'''import CC2Lean
open CC2Lean
namespace {name}
def pre (i : In) : Bool := match i.scalars with
  | [n] => i.regions.isEmpty && decide ({pre})
  | _ => false
def post (i : In) (o : Out) : Bool := match i.scalars with
  | [n] => o.regions.isEmpty && o.ret.toNat == {post}
  | _ => false
def contract : Contract := ⟨pre, post⟩
end {name}
''')
    return d
def prove(key, name, elf, post, want, pre='n.toNat < 256'):
    d = make(key, name, post, pre)
    r = prover.prove(d, O / f'{elf}.elf', d / 'out', 200)
    verdict = '-'
    if r['label'] in ('unconditional', 'start-data', 'conditional'):
        try: why, c = J.judge(d, O / f'{elf}.elf', d / 'out'); verdict = why or c.get('class', 'conditional' if c.get('conditional') else 'unconditional')
        except ValueError as e: verdict = f'refused: {e}'
    ok = 'ok' if r['label'] in want.split('/') and verdict in ('-', r['label']) else 'WRONG'
    m = d / 'out' / f'Meets{name}.lean'
    flags = re.findall(r'⟨⟨(0x[0-9a-f]+), (\d+), [^⟨⟩]*⟩, (true|false), (true|false)⟩', m.read_text()) if m.exists() else []
    say('CASE', key, 'label', r['label'], 'judge', verdict, 'wanted', want, ok, 'any_data', str(r.get('any_data'))[:70], 'seconds', r['seconds'])
    say('   data', ' '.join(f'{b}+{n}:{"loaded" if l == "true" else "free"},{"written" if w == "true" else "kept"}' for b, n, l, w in flags), 'cause', r['cause'][:90])
    return d
SD = 'conditional' if BASE else 'start-data'; UN = 'conditional' if BASE else 'unconditional'
weigh = prove('weigh', 'weigh', 'mill', 'n.toNat * 3 + 20', SD)
prove('fork', 'fork', 'mill', 'n.toNat + 1', SD)
prove('corner', 'corner', 'mill', 'n.toNat + 1', SD)
prove('same', 'same', 'mill', '3 * n.toNat', UN)
prove('first', 'first', 'mill', 'n.toNat + 4', 'unconditional')
prove('pick', 'pick', 'mill', '(n.toNat % 4 + 1) * 10', SD)
prove('zero', 'zero', 'mill', 'n.toNat', SD)
prove('sink', 'sink', 'mill', 'n.toNat + 9', UN)
prove('late', 'late', 'mill', 'n.toNat', UN)
prove('fixed', 'fixed', 'mill', 'n.toNat + 6', 'unconditional')
prove('gap', 'gap', 'mill', 'n.toNat', 'conditional/inconclusive')
prove('wrongweigh', 'weigh', 'mill', 'n.toNat * 3 + 21', 'inconclusive')
prove('wrongfork', 'fork', 'mill', 'n.toNat * 5 + 2', 'inconclusive')
prove('wrongsame', 'same', 'mill', '3 * n.toNat + 1', 'inconclusive')
prove('nopre', 'weigh', 'mill', 'n.toNat * 3 + 20', 'inconclusive', 'n.toNat < 256 ∧ 300 < n.toNat')
prove('rofork', 'fork', 'ro', 'n.toNat + 1', 'conditional/inconclusive')
prove('roweigh', 'weigh', 'ro', 'n.toNat * 3 + 20', 'conditional/inconclusive')
prove('rofixed', 'fixed', 'ro', 'n.toNat + 6', 'unconditional')
prove('rwxfork', 'fork', 'rwx', 'n.toNat + 1', 'conditional/inconclusive')
prove('rwxweigh', 'weigh', 'rwx', 'n.toNat * 3 + 20', 'conditional/inconclusive')
if BASE: sys.exit()

# ---- the judge, on changed modules of weigh
src = (weigh / 'out/Meetsweigh.lean').read_text()
env = lambda d: dict(os.environ, LEAN_PATH=f'{ROOT}/.lake/build/lib/lean:{d}')
part = {b: re.search(r'⟨⟨%s, \d+, [^⟨⟩]*⟩, true, (?:true|false)⟩' % b, src)[0] for b in ('0x8000', '0x8008', '0x8014', '0x9000')}
def cut(s, *bs):
    items = [v for b, v in part.items() if b not in bs]
    old = re.search(r'^  data := .*$', s, re.M)[0]
    return s.replace(old, '  data := [' + ', '.join(items) + ']')
def body(s, text):      # replace the theorem meets
    a = s.index('/-- The bytes meet the frozen contract. -/'); b = s.index('/-- The premises of `meets` can hold. -/')
    return s[:a] + text + '\n' + s[b:]
def case(key, text, want, elf='mill', contract=None, patch=None):
    d = O / f'j-{key}'; d.mkdir(); (d / 'Meetsweigh.lean').write_text(text)
    c = contract or weigh
    assert not prover.compile_contract(c, d)
    r = sp.run(['lean', '-o', 'Meetsweigh.olean', 'Meetsweigh.lean'], cwd=d, env=env(d), capture_output=True, text=True)
    if r.returncode: say('JUDGE', key, 'the module does not compile', 'wanted', want, 'CHECK', prover.first_error(r.stdout)[:150]); return
    keep = prover.start_class
    if patch: prover.start_class = lambda *a: patch
    try: why, ch = J.judge(c, O / f'{elf}.elf', d); got = why or ch['class']; more = ch.get('not_start_data', '')
    except ValueError as e: got, more = f'refused: {e}', ''
    finally: prover.start_class = keep
    ok = 'ok' if (got == want if want in ('start-data', 'conditional', 'unconditional') else got not in ('start-data', 'conditional', 'unconditional')) else 'WRONG'
    say('JUDGE', key, 'got', got[:170], 'wanted', want, ok, more[:120])
case('control', src, 'start-data')
case('reached-only', cut(src, '0x8014', '0x9000'), 'conditional')
case('one-missing', cut(src, '0x9000'), 'conditional')
case('zero-missing', cut(src, '0x8014'), 'conditional')
case('listed-free', src.replace(part['0x9000'], part['0x9000'].replace('⟩, true, ', '⟩, false, ')), 'conditional')
seg = lambda raw, b, n: f'⟨⟨{b}, {n}, {int.from_bytes(raw, "little"):#x}⟩, true, true⟩'
img = prover.Image(O / 'mill.elf'); g0 = next(g for g in img.data if g[0] == 0x8000)
whole = re.search(r'^  data := .*$', src, re.M)[0]
case('whole-segment', src.replace(whole, '  data := [' + seg(g0[2], '0x8000', g0[1]) + ', ' + part['0x9000'] + ']'), 'conditional')
case('half-section', src.replace(part['0x9000'], '⟨⟨0x9000, 8, 0x600000005⟩, true, false⟩'), 'refused')
case('two-halves', src.replace(part['0x9000'], '⟨⟨0x9000, 8, 0x600000005⟩, true, false⟩, ⟨⟨0x9008, 8, 0x800000007⟩, true, false⟩'), 'refused')
case('wrong-unreached-byte', src.replace(part['0x9000'], part['0x9000'].replace('0x8000000070000000600000005', '0x8000000070000000600000004')), 'refused')
case('constant-added', src.replace(part['0x9000'], part['0x9000'] + ', ' + seg(next(g for g in img.data if g[0] == 0xb000)[2], '0xb000', 16).replace('true, true', 'true, false')), 'start-data')
case('constant-written', src.replace(part['0x9000'], part['0x9000'] + ', ' + seg(next(g for g in img.data if g[0] == 0xb000)[2], '0xb000', 16)), 'refused')
case('other-order', src.replace(whole, '  data := [' + ', '.join([part['0x9000'], part['0x8014'], part['0x8008'], part['0x8000']]) + ']'), 'start-data')
proof = src[src.index('theorem meets'):src.index('/-- The premises of')]
case('extra-true', body(src, 'theorem meets_ : Meets target weigh.contract' + proof.split('weigh.contract', 1)[1] + '\ntheorem meets : 1 = 1 → Meets target weigh.contract := fun _ => meets_'), 'refused')
case('false-premise', body(src, 'theorem meets : False → Meets target weigh.contract := False.elim'), 'refused')
case('register', body(src, 'theorem meets_ : Meets target weigh.contract' + proof.split('weigh.contract', 1)[1] + '\ntheorem meets : ∀ i ps s, weigh.contract.pre i = true → Entry target i ps s → look s 5 = 0 → ∃ t, Run (tick target.code) (look s 1) s t ∧ Exit target weigh.contract i ps s t := fun i ps s p e _ => meets_ i ps s p e'), 'refused')
case('stack', body(src, 'theorem meets_ : Meets target weigh.contract' + proof.split('weigh.contract', 1)[1] + '\ntheorem meets : ∀ i ps s, weigh.contract.pre i = true → Entry target i ps s → byteAt s.memory (look s 2) = 0 → ∃ t, Run (tick target.code) (look s 1) s t ∧ Exit target weigh.contract i ps s t := fun i ps s p e _ => meets_ i ps s p e'), 'refused')
case('axiom', body(src, 'axiom cheat : Meets target weigh.contract\ntheorem meets : Meets target weigh.contract := cheat'), 'refused')
case('sorry', body(src, 'theorem meets : Meets target weigh.contract := sorry'), 'refused')
# the target lists a segment and its own sections, so its premises can't hold: Meets is true of nothing
both = src.replace(whole, '  data := [' + seg(g0[2], '0x8000', g0[1]).replace('true, true', 'false, false') + ', ' + ', '.join(part.values()) + ']')
empty = '''theorem meets : Meets target weigh.contract := by
  intro i ps s _ e
  have h := e.apart
  unfold blocks at h
  have h := (List.pairwise_append.1 (List.pairwise_cons.1 h).2).2.1
  simp only [target, List.map_cons, List.map_nil, dataBlock] at h
  have h := (List.pairwise_cons.1 h).1 _ (List.mem_cons_self)
  simp [Apart] at h'''
case('impossible-plain', body(both, empty), 'refused')
a, b = both.index('/-- The premises of `meets` can hold. -/'), both.index('#print axioms meets')
vac = both[:a] + both[a:b].split(':= by')[0] + ':= sorry\n\n' + both[b:]
case('impossible-sorry', body(vac, empty), 'refused')
noin = src[:src.index('/-- The premises of `meets` can hold. -/')] + '\n#print axioms meets\nend RV2Lean.Meetsweigh\n'
case('no-witness', noin, 'refused')
# Python says another class than the target has: does the kernel stop it?
case('python-says-start', cut(src, '0x9000'), 'refused', patch=('start-data', ''))
case('python-says-unconditional', src, 'refused', patch=('unconditional', ''))
case('python-says-conditional', src, 'refused', patch=('conditional', 'x'))
# the image isn't the one of the module: one byte of a section that weigh never reads
raw = bytearray((O / 'mill.elf').read_bytes()); raw[0x2000] ^= 1; (O / 'bent.elf').write_bytes(raw)
case('other-elf', src, 'refused', elf='bent')
# the contract file brings the judge's own names
evil = O / 'evil'; shutil.copytree(weigh, evil, ignore=shutil.ignore_patterns('out'))
(evil / 'Contract.lean').write_text((evil / 'Contract.lean').read_text() + '\ntheorem RV2Lean.Expectedweigh.klass : True := trivial\n')
case('contract-brings-klass', src, 'refused', contract=evil)
evil2 = O / 'evil2'; shutil.copytree(weigh, evil2, ignore=shutil.ignore_patterns('out'))
(evil2 / 'Contract.lean').write_text((evil2 / 'Contract.lean').read_text() + '\nmacro_rules | `(true) => `(false)\n')
case('contract-macro', cut(src, '0x9000'), 'conditional', contract=evil2)
say('END')
