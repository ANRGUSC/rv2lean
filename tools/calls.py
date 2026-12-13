"""Compose a proved straight-line leaf with an ILP32 caller and a spill slot."""
from textwrap import indent

PURE = {"addi","andi","ori","xori","slli","srli","add","mul","xor","or","and","sltu","mulhu"}


def compose(L, start, alu):
    code, pc, graph = L.code, L.pc, L.graph
    if len(graph.calls)!=1 or graph.loops: return ""
    site, target = next(iter(graph.calls.items()))
    if target is None: return ""
    path = sorted(graph.reachable)
    leaf = sorted(graph.visit(target))
    if (not path or path!=list(range(start,path[-1]+1)) or len(path)>16 or
            not 2<=len(leaf)<=10 or leaf!=list(range(target,leaf[-1]+1)) or
            set(path)&set(leaf) or site not in path or site+1 not in path):
        return ""
    if code[leaf[-1]].op!="jalr" or code[path[-1]].op!="jalr": return ""
    if code[site].args[0]!=1: return ""
    pair = code[site].op=="jalr"
    if site-start < 2+pair: return ""
    def op(i): return code[i].op, code[i].args
    if op(start)[0]!="addi" or op(start)[1][:2]!=(2,2): return ""
    size = -op(start)[1][2]
    if size<=0 or size%16: return ""
    if op(start+1)[0]!="sw" or op(start+1)[1][:2]!=(2,1): return ""
    off = op(start+1)[1][2]
    if off<0 or off%4 or off+4>size or site!=start+2+pair: return ""
    after=path[path.index(site)+1:-1]
    # Classify by effects, allowing independent updates and reloads to commute.
    if not after or op(after[-1])!=("addi",(2,2,size)): return ""
    restore = [i for i in after[:-1] if op(i)==("lw",(1,2,off))]
    if len(restore)!=1: return ""
    reload = restore[0]
    ops = [i for i in after[:-1] if i!=reload]
    if any(code[i].op not in PURE or code[i].args[:2]!=(10,10) or
           not code[i].op.endswith("i") for i in ops): return ""
    pre = "C." if L.c else ""
    tick=f"({pre}dispatch image.base blocks)"
    data=lambda i,a,x: f"C.data {L.widths[i]} {a} ({x})" if L.c else x
    jump=lambda i,a: f"C.jumpTo {a} {L.widths[i]}" if L.c else f"jump {a}"
    link = hex(pc[site+1])
    dest = hex(pc[target])
    regs = {0:"0",10:"x"}
    states=[f"let r0 := resume seed {dest}"]
    steps=[]
    for j,i in enumerate(leaf[:-1]):
        ins=code[i]
        d=ins.args[0]
        if ins.op not in PURE or d not in (5,6,7,10,11,12,13,14,15,16,17,28,29,30,31):
            return ""
        try:
            expr=alu(ins,regs.__getitem__)
        except KeyError:
            return ""
        if len(expr)>2000: return ""
        regs[d]=f"(mask ({expr}))"
        raw=alu(ins,lambda reg:f"(read r{j} {reg})")
        states.append(f"let r{j+1} := {L.fall(i)} (write r{j} {d} ({raw}))")
        steps.append(f"rw [{L.advance(i, 'r'+str(j+1),'rfl')}]")
    if regs[10]=="x": return ""
    i=leaf[-1]
    prev=f"r{len(leaf)-1}"
    states.append(f"let last := {{{prev} with pc := {link}}}")
    proof=(f"change {jump(i,prev)} 0 (addr {prev} 1 0 &&& 0xfffffffe) = _; "
           f"unfold addr; rw [show read {prev} 1 = {link} from ra]; rfl")
    steps.append(f"rw [{L.advance(i,'last',proof)}]")
    steps.append("rfl")
    pretty=regs[10]
    raw={0:"0",10:"(read seed 10)"}
    for i in leaf[:-1]:
        raw[code[i].args[0]]=f"(mask (mask ({alu(code[i],raw.__getitem__)})))"
    body=lambda lines:indent("\n".join(lines),"  ")
    f="(leaf (mask x))"
    for i in ops:
        f=f"(mask ({alu(code[i],lambda _:f)}))"
    caller=[f"let a := enter image.entry x y z s",
            f"let b := {L.fall(start)} (write a 2 (addImm (read a 2) (-{size})))",
            f"have low : read b 2 = p := by",
            f"  change mask (mask (addImm (read s 2) (-Int.ofNat {size}))) = p",
            f"  rw [sp, shiftSP _ {size} (by omega) bound, Nat.add_sub_cancel]",
            f"have ok : p + {off} < modulus := by omega",
            f"let c := {{{L.fall(start+1)} b with memory := m, events := s.events ++ [Event.store (p+{off}) 4 0]}}"]
    def step(i,t,ev="rfl"):
        return f"rw [{L.advance(i,t,ev)}]"
    caller += [f"refine ⟨{len(path)+len(leaf)}, ?_⟩",f"rw [{pre}specialize checked]",step(start,"b")]
    store=data(start+1,"b",f"storeResult b (addr b 2 (Int.ofNat {off})) 4 (read b 1)")
    caller.append(step(start+1,"c",f"change {store} = _; rw [stackAddr b p {off} low ok, show read b 1 = 0 from rfl]; unfold storeResult; rw [slot.spillAt b rfl]; rfl"))
    src="c"
    if pair:
        upper=code[site-1].args[1]
        caller += [f"let page := {L.fall(site-1)} (write c 1 (c.pc + {upper} * 4096))",step(site-1,"page")]
        src="page"
        addr=(pc[site-1]+upper*4096)%(1<<32)
        ev=(f"change {jump(site,src)} 1 (addr {src} 1 ({code[site].args[2]}) &&& 0xfffffffe) = _; "
            f"unfold addr; rw [show read {src} 1 = {addr} from rfl]; rfl")
    else:
        ev=(f"change {jump(site,src)} 1 (unsigned (Int.ofNat {src}.pc + ({code[site].args[1]}))) = _; "
            f"rw [show {src}.pc = {pc[site]} from rfl]; rfl")
    caller += [f"let d := {{write {src} 1 {link} with pc := {dest}}}",step(site,"d",ev),
               f"rw [show drive {tick} 0 {len(after)+1+len(leaf)} d = drive {tick} 0 {len(after)+1} (leafEffect d) from leaf_segment d rfl {len(after)+1}]", "let e := leafEffect d",
               "have leafValue : read e 10 = leaf (mask x) := leaf_result d"]
    src="e"
    value="(read e 10)"
    for j,i in enumerate(after):
        t=f"t{j}"
        if i==reload:
            state=f"{{{L.fall(i)} (write {src} 1 0) with events := {src}.events ++ [Event.load (p+{off}) 4]}}"
            load=data(i,src,f"loadResult {src} (addr {src} 2 (Int.ofNat {off})) 4 (fun v => next (write {src} 1 v))")
            ev=(f"change {load} = _; rw [stackAddr {src} p {off} low ok]; unfold loadResult; "
                f"rw [slot.loadAt {src} rfl]; rfl")
        else:
            d=code[i].args[0]
            expr=alu(code[i],lambda r:f"(read {src} {r})")
            state=f"{L.fall(i)} (write {src} {d} ({expr}))"
            ev="rfl"
            if d==10: value=f"(mask (mask ({alu(code[i],lambda _:value)})))"
        caller += [f"let {t} := {state}",step(i,t,ev)]
        src=t
    width = f" {L.widths[path[-1]]}" if L.c else ""
    caller += [f"let u := {{{src} with pc := 0}}",step(path[-1],"u",f"exact {pre}ret_zero {src}{width} rfl"),
               "have hx : read u 10 = call x := by",f"  change {value} = _",
               "  rw [leafValue]", "  simp only [call, mask_mask]" if ops else "  rfl",
               "have hs : read u 2 = read a 2 := by",
               f"  change mask (mask (addImm (read b 2) (Int.ofNat {size}))) = read s 2",
               f"  rw [low, raiseSP p {size} bound, sp]",
               "have fr : frame u = frame a := by",
               "  unfold frame; rw [List.map_cons, List.map_cons, hs]; rfl",
               "rw [← hx, show frame (enter image.entry x y z s) = frame u from fr.symm]",
               "rfl"]
    return f"""def leaf (x : Nat) := {pretty}
def call (x : Nat) := {f}

def leafEffect (seed : State) : State :=
{body(states)}
  last

/-- Reusable machine contract at this link address, for arbitrary remaining fuel. -/
theorem leaf_segment (seed : State) (ra : read seed 1 = {link}) (n : Nat) :
    drive {tick} 0 (n + {len(leaf)}) (resume seed {dest}) =
      drive {tick} 0 n (leafEffect seed) := by
{body(states+steps)}

theorem leaf_result (seed : State) : read (leafEffect seed) 10 = leaf (read seed 10) := by
  change {raw[10]} = _
  simp only [leaf, mask_mask]

/-- p is the address of the private frame after allocation. -/
theorem call_correct (x y z p : Nat) (s : State) (m : List Byte)
    (sp : read s 2 = p+{size}) (bound : p+{size} < modulus)
    (slot : StackSlot s (p+{off}) m) :
    Total ({pre}machine image) (enter image.entry x y z s) (call x) m
      ((s.events ++ [Event.store (p+{off}) 4 0]) ++ [Event.load (p+{off}) 4]) := by
{body(caller)}

"""
