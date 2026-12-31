import json,pathlib
o=pathlib.Path(__import__('sys').argv[1]); R,W='region','u32'
c={
'gapped':('gapped',[R,W,W],'[n, _]','[p]',"[p']",'p.length == n.toNat',"p' == List.replicate n.toNat 7"),
'once':('once',[R,W],'[n]','[p]',"[p']",'p.length == n.toNat',"p' == List.replicate n.toNat 7"),
'stopz':('stopz',[R,W],'[n]','[p]',"[p']",'p.length == n.toNat',"p' == List.replicate n.toNat 7"),
'spill':('spill',[R,R,W],'[n]','[p, q]',"[_, q']",'n.toNat ≤ p.length + q.length && 1000 ≤ q.length',"q' == q"),
'smear':('smear',[R,W],'[n]','[p]',"[p']",'p.length == n.toNat && 1 ≤ n.toNat',"p' == p.take 1 ++ p.take (n.toNat - 1)"),
'slide':('slide',[R,W],'[n]','[p]',"[p']",'p.length == n.toNat + 1',"p' == p.drop 1 ++ p.drop n.toNat"),
'brink':('spill',[R,R,W],'[n]','[p, q]',"[_, q']",'n.toNat ≤ p.length + q.length && 1000 ≤ p.length && 1000 ≤ q.length',"q' == q"),
'keeps':('spill',[R,R,W],'[n]','[p, q]',"[_, q']",'n.toNat ≤ p.length',"q' == q"),
'endless':('endless',[W],'[n]','[]','[]','true','true'),
'ends':('endless',[W],'[n]','[]','[]','n.toNat < 4294967295','true'),
'pairs':('pairs',[R,W],'[n]','[p]',"[p']",'p.length == 2 * n.toNat',"p' == List.replicate (2 * n.toNat) 7"),
'pairs-bad':('pairs',[R,W],'[n]','[p]',"[p']",'p.length == 2 * n.toNat + 1',"p' == List.replicate (2 * n.toNat + 1) 7"),
}
for k,(f,kinds,sc,rg,rg2,pre,post) in c.items():
    d=o/k; d.mkdir(exist_ok=True)
    (d/'contract.json').write_text(json.dumps({'id':f,'params':[{'name':f'a{i}','kind':x} for i,x in enumerate(kinds)],'returns':'void'}))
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
