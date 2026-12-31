import json, pathlib, sys
# Reviewer's own cases for pull request 60. Not for merging.
o = pathlib.Path(sys.argv[1]); R, W, B = 'region', 'u32', 'u8'
z = 's.idxOf 0 + 1 == s.length'
def walk(pre, post, s=b'ab\0', f='walk'): return (f, [R], '[]', '[s]', "[s']", pre, "s' == s && " + post, [], [s], 'u32')
def flag(post): return ('flag', [R, W, W, W], '[a, b, c]', '[p]', "[p']", 'a.toNat ≤ 40 && b.toNat ≤ 40 && c.toNat ≤ 40 && p.length == 130', "p' == " + post, [2, 1, 3], [bytes(130)], 'void')
c = {
 # searches
 'ok-walk': walk(z + ' && s.length ≤ 500', 'o.ret.toNat + 1 == s.length'),
 'ok-walk-mid': walk('s.idxOf 0 < s.length && s.length ≤ 500', 'o.ret.toNat == s.idxOf 0', b'ab\0cd'),
 'ok-wipe': ('wipe', [R, R], '[]', '[s, t]', "[s', t']", z + ' && s.length ≤ 300 && t.length == s.length', "s' == s && t' == List.replicate (s.length - 1) 7 ++ t.drop (s.length - 1)", [], [b'ab\0', b'xyz'], 'void'),
 'bad-nopromise': walk('s.idxOf 0 ≤ s.length && 1 ≤ s.length && s.length ≤ 500', "s' == s"),
 'bad-beyond': walk('s.idxOf 0 < s.length + 1 && 1 ≤ s.length && s.length ≤ 500', "s' == s"),
 'bad-none': walk('s.idxOf 0 == s.length && 1 ≤ s.length && s.length ≤ 500', "s' == s", b'abc'),
 'bad-otherbyte': walk('s.idxOf 1 < s.length && s.length ≤ 500', "s' == s", b'a\0\1'),
 'bad-semi': walk('s.idxOf 0x3b + 1 == s.length && s.length ≤ 500', 'o.ret.toNat + 1 == s.length', b'ab;', 'semi'),
 'bad-late': walk('s.idxOf 0 < s.length && 2 ≤ s.length && s.length ≤ 500', "s' == s", b'ab\0', 'late'),
 'bad-skip': walk(z + ' && s.length ≤ 500', "s' == s", b'ab\0', 'skip'),
 'bad-region': ('pair', [R, R], '[]', '[a, b]', "[a', b']", 'b.idxOf 0 < b.length && 1 ≤ a.length && a.length ≤ 200 && b.length ≤ 200', "a' == a", [], [b'a\0', b'b\0'], 'u32'),
 'bad-first': walk(z + ' && s.length ≤ 500', 'o.ret.toNat == if s.length == 1 then 1 else s.length - 1'),
 'bad-longest': walk(z + ' && s.length ≤ 500', 'o.ret.toNat == if s.length == 500 then 498 else s.length - 1'),
 'bad-wipe-first': ('wipe', [R, R], '[]', '[s, t]', "[s', t']", z + ' && s.length ≤ 300 && t.length == s.length', "s' == s && t' == if s.length == 1 then [7] else List.replicate (s.length - 1) 7 ++ t.drop (s.length - 1)", [], [b'ab\0', b'xyz'], 'void'),
 # conditionals at the end of a path
 'c-flag': flag('List.replicate a.toNat 1 ++ List.replicate b.toNat 2 ++ List.replicate c.toNat 3 ++ p.drop (a.toNat + b.toNat + c.toNat)'),
 'c-flag-r': flag('List.replicate a.toNat 1 ++ (List.replicate b.toNat 2 ++ (List.replicate c.toNat 3 ++ p.drop (a.toNat + b.toNat + c.toNat)))'),
 'c-flag-if': flag('if c == 0 then (if b == 0 then List.replicate a.toNat 1 ++ p.drop a.toNat else List.replicate a.toNat 1 ++ List.replicate b.toNat 2 ++ p.drop (a.toNat + b.toNat)) else List.replicate a.toNat 1 ++ List.replicate b.toNat 2 ++ List.replicate c.toNat 3 ++ p.drop (a.toNat + b.toNat + c.toNat)'),
 'x-flag': flag('List.replicate a.toNat 1 ++ List.replicate b.toNat 2 ++ List.replicate c.toNat 2 ++ p.drop (a.toNat + b.toNat + c.toNat)'),
 'c-pick': ('pick', [R, W, B, B, B], '[n, a, b, c]', '[p]', "[p']", 'p.length == n.toNat && n.toNat ≤ 1000', "p' == List.replicate n.toNat (if a == 0 then 4 else if b == 0 then 3 else if c == 0 then 2 else 1)", [2, 1, 1, 0], [b'ab'], 'void'),
 'c-pick-or': ('pick', [R, W, B, B, B], '[n, a, b, c]', '[p]', "[p']", 'p.length == n.toNat && n.toNat ≤ 1000 && c != 0', "p' == if a == 0 || b == 0 then (if a == 0 then List.replicate n.toNat 4 else List.replicate n.toNat 3) else List.replicate n.toNat 1", [2, 1, 1, 1], [b'ab'], 'void'),
 'c-dent': ('dent', [R, W, W], '[n, k]', '[p]', "[p']", 'p.length == n.toNat && k.toNat < n.toNat && n.toNat ≤ 1000', "p' == List.replicate k.toNat 4 ++ [9] ++ List.replicate (n.toNat - k.toNat - 1) 4", [3, 1], [b'abc'], 'void'),
 'c-fork': ('fork', [R, W, W, B, B], '[n, m, a, b]', '[p]', "[p']", 'p.length == n.toNat && m.toNat ≤ n.toNat && n.toNat ≤ 1000', "p' == if a == 0 then List.replicate n.toNat 0 else if b == 0 then p.take m.toNat ++ List.replicate (n.toNat - m.toNat) 6 else List.replicate m.toNat 5 ++ p.drop m.toNat", [3, 1, 1, 1], [b'abc'], 'void'),
 'c-tint': ('tint', [R, W, B, B], '[n, a, b]', '[p]', "[p']", 'p.length == n.toNat && n.toNat ≤ 1000', "p' == if a == 0 then (if b == 0 then p.map (· ^^^ 0x22) else p.map (· ^^^ 0x62)) else if b == 0 then p.map (· ^^^ 0x11) else p.map (· ^^^ 0x51)", [2, 1, 0], [b'ab'], 'void'),
 'c-grade': ('grade', [R, B, B, B], '[a, b, c]', '[p]', "[p']", '3 ≤ p.length', "p' == if a == 0 then p.take 2 ++ [4] ++ p.drop 3 else if b == 0 then p.take 1 ++ [3] ++ p.drop 2 else (if c == 0 then 2 else 1) :: p.drop 1", [1, 1, 0], [b'abcd'], 'void'),
 'c-edge': ('edge', [R, W, B], '[n, a]', '[p]', "[p']", 'p.length == n.toNat', "p' == if n.toNat ≤ 4 then p else if n.toNat = 5 then p.take 4 ++ [a.setWidth 8] else p.take 4 ++ [a.setWidth 8, a.setWidth 8 + 1] ++ p.drop 6", [7, 3], [b'abcdefg'], 'void'),
 'c-tail3': ('tail3', [R, W, B], '[n, a]', '[p]', "[p']", 'p.length == n.toNat && 2 ≤ n.toNat', "p' == (if a.toNat % 256 < 10 then 1 else if a.toNat % 256 < 100 then 2 else 3) :: n.setWidth 8 :: p.drop 2", [3, 50], [b'abc'], 'void'),
 # second batch
 'd-rung': ('rung', [R, W, B], '[n, a]', '[p]', "[p']", 'p.length == n.toNat', "p' == if n.toNat ≤ 3 then p else if n.toNat ≤ 7 then p.take 3 ++ [a.setWidth 8] ++ p.drop 4 else if n.toNat ≤ 11 then p.take 3 ++ [a.setWidth 8] ++ (p.drop 4).take 3 ++ [a.setWidth 8 + 1] ++ p.drop 8 else p.take 3 ++ [a.setWidth 8] ++ (p.drop 4).take 3 ++ [a.setWidth 8 + 1] ++ (p.drop 8).take 3 ++ [a.setWidth 8 + 2] ++ p.drop 12", [13, 3], [bytes(13)], 'void'),
 'd-door': ('door', [R, W, B, B], '[n, a, b]', '[p]', "[p']", 'p.length == n.toNat', "p' == if n.toNat ≤ 2 then p else if a == 0 then 3 :: p.drop 1 else if b == 0 then p.take 1 ++ [2] ++ p.drop 2 else p.take 2 ++ [1] ++ p.drop 3", [4, 1, 0], [b'abcd'], 'void'),
 'd-edge2': ('edge', [R, W, B], '[n, a]', '[p]', "[p']", 'p.length == n.toNat', "p' == if 4 < n.toNat then (if 5 < n.toNat then p.take 4 ++ (a.setWidth 8 :: (a.setWidth 8 + 1) :: p.drop 6) else p.take 4 ++ [a.setWidth 8]) else p", [7, 3], [b'abcdefg'], 'void'),
 'd-four': ('four', [R, W, W], '[a, b]', '[p]', "[p']", 'a.toNat ≤ 100 && b.toNat ≤ 100 && p.length == 210', "p' == 8 :: (List.replicate a.toNat 1 ++ 7 :: List.replicate b.toNat 2) ++ p.drop (a.toNat + b.toNat + 2)", [2, 1], [bytes(210)], 'void'),
 'd-cut': ('cut', [R, W, R, W], '[n, k]', '[s, p]', "[s', p']", 's.length == n.toNat && p.length == k.toNat && n.toNat ≤ 200 && k.toNat ≤ 200', "s' == s && p' == if k.toNat ≤ n.toNat then s.take k.toNat else if n.toNat == 0 then List.replicate k.toNat 0x20 else s ++ List.replicate (k.toNat - n.toNat) 0x20", [2, 3], [b'ab', b'xyz'], 'void'),
 'y-cut': ('cut', [R, W, R, W], '[n, k]', '[s, p]', "[s', p']", 's.length == n.toNat && p.length == k.toNat && n.toNat ≤ 200 && k.toNat ≤ 200', "s' == s && p' == if k.toNat ≤ n.toNat then s.take k.toNat else if n.toNat == 199 then List.replicate k.toNat 0x20 else s ++ List.replicate (k.toNat - n.toNat) 0x20", [2, 3], [b'ab', b'xyz'], 'void'),
 # third batch
 'm-both': ('both', [R, R, W], '[x]', '[s, t]', "[s', t']", z + ' && s.length ≤ 300 && t.length == s.length', "s' == s && t' == List.replicate (s.length - 1) 7 ++ t.drop (s.length - 1) && o.ret.toNat == if x.toNat % 4096 < 2048 then 3 else 9", [2047], [b'ab\0', b'xyz'], 'u32'),
 'w-both': ('both', [R, R, W], '[x]', '[s, t]', "[s', t']", z + ' && s.length ≤ 300 && t.length == s.length', "s' == s && t' == List.replicate (s.length - 1) 7 ++ t.drop (s.length - 1) && o.ret.toNat == if x.toNat % 4096 < 2047 then 3 else 9", [2047], [b'ab\0', b'xyz'], 'u32'),
 'm-only': ('only', [W], '[x]', '[]', "[]", 'true', "o.ret.toNat == if x.toNat % 4096 < 2048 then 3 else 9", [5], [], 'u32'),
 'w-only': ('only', [W], '[x]', '[]', "[]", 'true', "o.ret.toNat == if x.toNat % 4096 < 2047 then 3 else 9", [5], [], 'u32'),
}
for k, (f, kinds, sc, rg, rg2, pre, post, xs, rs, ret) in c.items():
    d = o / k; d.mkdir(exist_ok=True)
    (d / 'contract.json').write_text(json.dumps({'id': f, 'params': [{'name': f'a{i}', 'kind': x} for i, x in enumerate(kinds)], 'returns': ret}))
    (d / 's.bin').write_bytes(b''.join(v.to_bytes(8, 'little') for v in xs) + b''.join(len(r).to_bytes(4, 'little') + r for r in rs))
    (d / 'Contract.lean').write_text(f'''import CC2Lean
open CC2Lean
namespace {f}
def pre (i : In) : Bool := match i.scalars, i.regions with
  | {sc}, {rg} => {pre}
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | {sc}, {rg}, {rg2} => {post}
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
end {f}
''')
(o / 'names').write_text('\n'.join(f'{k} {v[0]}' for k, v in c.items()) + '\n')
