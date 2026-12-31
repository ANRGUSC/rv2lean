import json,pathlib,sys
o=pathlib.Path(sys.argv[1]); R,W='region','u32'
T='n.toNat ≤ 50 && m.toNat ≤ 50 && a.length == n.toNat && b.length == m.toNat && p.length == n.toNat && q.length == m.toNat'
tw=lambda post,x='':('twin',[R,W,R,W,R,R],'[n, m]','[a, b, p, q]',"[a', b', p', q']",T+x,"a' == a && b' == b && p' == a.map (· + 1) && "+post,[2,3],[b'ab',b'cde',b'xx',b'yyy'])
K='n.toNat ≤ 50 && m.toNat ≤ 50 && p.length == n.toNat && q.length == m.toNat'
F="p' == List.replicate n.toNat 1 && q' == List.replicate m.toNat 2 && "
se=lambda post:('stamp',[R,W,R,W],'[n, m]','[p, q]',"[p', q']",K+' && 3 ≤ n.toNat',"q' == List.replicate m.toNat 6 && "+post,[4,1],[b'abcd',b'x'])
c={
'ok-dye':('dye',[R,W],'[n]','[p]',"[p']",'p.length == n.toNat',"p' == List.replicate n.toNat 0x21",[2],[b'ab']),
'bad-last':('dye',[R,W],'[n]','[p]',"[p']",'p.length == n.toNat && 1 ≤ n.toNat',"p' == List.replicate (n.toNat - 1) 0x21 ++ [0x22]",[2],[b'ab']),
'bad-shy':('shy',[R,W],'[n]','[p]',"[p']",'p.length == n.toNat && 1 ≤ n.toNat',"p' == List.replicate n.toNat 0x21",[2],[b'ab']),
'bad-wrap':('less',[R,W],'[n]','[p]',"[p']",'p.length == n.toNat',"p' == List.replicate (n.toNat - 16) 3 ++ p.drop (n.toNat - 16)",[17],[bytes(17)]),
'ok-wrap':('less',[R,W],'[n]','[p]',"[p']",'p.length == n.toNat && 16 ≤ n.toNat',"p' == List.replicate (n.toNat - 16) 3 ++ p.drop (n.toNat - 16)",[17],[bytes(17)]),
'bad-incl':('incl',[R,W],'[n]','[p]',"[p']",'n.toNat ≤ 90 && p.length == n.toNat',"p' == List.replicate n.toNat 5",[2],[b'ab']),
'ok-incl':('incl',[R,W],'[n]','[p]',"[p']",'n.toNat ≤ 90 && p.length == n.toNat + 1',"p' == List.replicate (n.toNat + 1) 5",[2],[b'abc']),
'ok-twin':tw("q' == b.map (· ^^^ 9)"),
'bad-twin':tw("q' == b.map (· ^^^ 8)"),
'bad-twin-end':tw("q' == (b.map (· ^^^ 9)).take (m.toNat - 1) ++ [0]",' && 1 ≤ m.toNat'),
'bad-tick':('tick',[R,W,R,W,R],'[n, m]','[p, q, r]',"[p', q', r']",K+' && r.length == 1',F+"r' == [1]",[2,1],[b'ab',b'x',b'z']),
'ok-tick':('tick',[R,W,R,W,R],'[n, m]','[p, q, r]',"[p', q', r']",K+' && r.length == 1',F+"r'.length == 1",[2,1],[b'ab',b'x',b'z']),
'ok-seal':se("p' == [4, 4, 9] ++ List.replicate (n.toNat - 3) 4"),
'bad-seal':se("p' == List.replicate n.toNat 4"),
}
for k,(f,kinds,sc,rg,rg2,pre,post,xs,rs) in c.items():
    d=o/k; d.mkdir(exist_ok=True)
    (d/'contract.json').write_text(json.dumps({'id':f,'params':[{'name':f'a{i}','kind':x} for i,x in enumerate(kinds)],'returns':'void'}))
    (d/'s.bin').write_bytes(b''.join(v.to_bytes(8,'little') for v in xs)+b''.join(len(r).to_bytes(4,'little')+r for r in rs))
    (d/'Contract.lean').write_text(f'''import CC2Lean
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
