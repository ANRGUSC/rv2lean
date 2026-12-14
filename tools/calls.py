"""Compose unary leaf contracts at direct calls inside a private ILP32 frame."""
from textwrap import indent

from cfg import RETURN
from slices import Mismatch, VOLATILE, need

IMM = {"addi", "andi", "ori", "xori", "slli", "srli", "srai"}
PURE = IMM | {"add", "mul", "xor", "or", "and", "sltu", "mulhu"}


def compose(layout, start, alu):
    if not layout.graph.calls or layout.graph.loops:
        return ""
    try:
        return generate(layout, start, alu)
    except (Mismatch, KeyError):
        return ""


def block(lines):
    return indent("\n".join(lines), "  ")


def jump(L, i, src):
    return f"C.jumpTo {src} {L.widths[i]}" if L.c else f"jump {src}"


def contract(L, target, name, alu, tick):
    """Derive one theorem per distinct target, independent of return address."""
    leaf = sorted(L.graph.visit(target))
    need(2 <= len(leaf) <= 12 and leaf == list(range(target, leaf[-1]+1)))
    need(not L.graph.reachable.intersection(leaf))
    need(L.code[leaf[-1]].op == "jalr" and L.code[leaf[-1]].args == RETURN)
    dest = hex(L.pc[target])
    states = [f"let r0 := resume seed {dest}"]
    steps = []
    pretty = {0: "0", 10: "x"}
    raw = {0: "0", 10: "(read seed 10)"}
    for j, i in enumerate(leaf[:-1]):
        ins = L.code[i]
        d = ins.args[0]
        need(ins.op in PURE and d in VOLATILE)
        for terms, fmt in [(pretty, "(mask ({}))"), (raw, "(mask (mask ({})))")]:
            expr = alu(ins, terms.__getitem__)
            need(len(expr) < 4096)
            terms[d] = fmt.format(expr)
        rhs = alu(ins, lambda reg: f"(read r{j} {reg})")
        states.append(f"let r{j+1} := {L.fall(i)} (write r{j} {d} ({rhs}))")
        steps.append(f"rw [{L.advance(i, 'r'+str(j+1), 'rfl')}]")
    need(pretty[10] != "x")
    i = leaf[-1]
    prev = f"r{len(leaf)-1}"
    states.append(f"let last := {{{prev} with pc := link}}")
    proof = (f"change {jump(L,i,prev)} 0 (addr {prev} 1 0 &&& 0xfffffffe) = _; "
             f"rw [show addr {prev} 1 0 &&& 0xfffffffe = link from ra]; "
             f"unfold {'C.jumpTo' if L.c else 'jump'}; simp only [aligned,ite_true]; rfl")
    steps += [f"rw [{L.advance(i,'last',proof)}]", "rfl"]
    return len(leaf), f"""def {name} (x : Nat) := {pretty[10]}

def {name}Effect (seed : State) (link : Nat) : State :=
{block(states)}
  last

/-- Reusable at any aligned return address with arbitrary remaining fuel. -/
theorem {name}_segment (seed : State) (link : Nat)
    (ra : addr seed 1 0 &&& 0xfffffffe = link)
    (aligned : link % {2 if L.c else 4} = 0) (n : Nat) :
    drive {tick} 0 (n + {len(leaf)}) (resume seed {dest}) =
      drive {tick} 0 n ({name}Effect seed link) := by
{block(states+steps)}

theorem {name}_result (seed : State) (link : Nat) :
    read ({name}Effect seed link) 10 = {name} (read seed 10) := by
  change {raw[10]} = _
  simp only [{name}, mask_mask]

"""


def generate(L, start, alu):
    code, pc, graph = L.code, L.pc, L.graph
    path = sorted(graph.reachable)
    need(path == list(range(start, path[-1]+1)) and 6 <= len(path) <= 36)
    sites = [i for i in path if i in graph.calls]
    need(1 <= len(sites) <= 8)
    need(all(code[i].args[0] == 1 and graph.calls[i] is not None for i in sites))
    pre = "C." if L.c else ""
    tick = f"({pre}dispatch image.base blocks)"
    contracts, lengths, names = [], {}, {}
    for site in sites:
        dest = graph.calls[site]
        if dest not in names:
            names[dest] = "leaf" if not names else f"leaf{len(names)+1}"
            lengths[dest], theorem = contract(L, dest, names[dest], alu, tick)
            contracts.append(theorem)

    def op(i):
        return code[i].op, code[i].args

    # Infer the frame and spill/reload from their effects. Independent
    # updates may occur on either side of the spill and the restore.
    need(op(start)[0] == "addi" and op(start)[1][:2] == (2,2))
    size = -op(start)[1][2]
    need(size > 0 and size % 16 == 0 and op(path[-1]) == ("jalr",RETURN))
    release = path[-2]
    need(op(release) == ("addi",(2,2,size)))
    spills = [i for i in path if op(i)[0] == "sw" and op(i)[1][:2] == (2,1)]
    need(len(spills) == 1)
    spill = spills[0]
    off = op(spill)[1][2]
    need(0 <= off <= size-4 and off % 4 == 0)
    restores = [i for i in path if op(i) == ("lw",(1,2,off))]
    need(len(restores) == 1)
    reload = restores[0]
    pages = {i-1 for i in sites if code[i].op == "jalr"}
    need(spill < min(sites + list(pages)) and sites[-1] < reload < release)

    def data(i, src, expr):
        return f"C.data {L.widths[i]} {src} ({expr})" if L.c else expr

    def step(i, state, ev="rfl"):
        return f"rw [{L.advance(i,state,ev)}]"

    fuel = len(path) + sum(lengths[graph.calls[i]] for i in sites)
    caller = ["let a := enter image.entry x y z s",
              f"let b := {L.fall(start)} (write a 2 (addImm (read a 2) (-{size})))",
              "have low : read b 2 = p := by",
              f"  change mask (mask (addImm (read s 2) (-Int.ofNat {size}))) = p",
              f"  rw [sp, shiftSP _ {size} (by omega) bound, Nat.add_sub_cancel]",
              f"have ok : p + {off} < modulus := by omega",
              f"refine ⟨{fuel}, ?_⟩", f"rw [{pre}specialize checked]", step(start,"b")]
    fuel -= 1
    src, value, fact = "b", "(mask x)", "rfl"
    for i in path[1:-1]:
        ins = code[i]
        t = f"t{i}"
        fuel -= 1
        ev = "rfl"
        if i == spill:
            state = f"{{{L.fall(i)} {src} with memory := m, events := s.events ++ [Event.store (p+{off}) 4 0]}}"
            store = data(i,src,f"storeResult {src} (addr {src} 2 (Int.ofNat {off})) 4 (read {src} 1)")
            ev = (f"change {store} = _; rw [stackAddr {src} p {off} low ok, show read {src} 1 = 0 from rfl]; "
                  f"unfold storeResult; rw [slot.spillAt {src} rfl]; rfl")
        elif i == reload:
            state = f"{{{L.fall(i)} (write {src} 1 0) with events := {src}.events ++ [Event.load (p+{off}) 4]}}"
            load = data(i,src,f"loadResult {src} (addr {src} 2 (Int.ofNat {off})) 4 (fun v => next (write {src} 1 v))")
            ev = (f"change {load} = _; rw [stackAddr {src} p {off} low ok]; unfold loadResult; "
                  f"rw [slot.loadAt {src} rfl]; rfl")
        elif i in pages:
            need(ins.op == "auipc" and ins.args[0] == 1)
            state = f"{L.fall(i)} (write {src} 1 ({src}.pc + {ins.args[1]} * 4096))"
        elif i in sites:
            target = graph.calls[i]
            link, name = hex(pc[i+1]), names[target]
            if ins.op == "jalr":
                addr = (pc[i-1]+code[i-1].args[1]*4096) % (1 << 32)
                ev = (f"change {jump(L,i,src)} 1 (addr {src} 1 ({ins.args[2]}) &&& 0xfffffffe) = _; "
                      f"unfold addr; rw [show read {src} 1 = {addr} from rfl]; rfl")
            else:
                ev = (f"change {jump(L,i,src)} 1 (unsigned (Int.ofNat {src}.pc + ({ins.args[1]}))) = _; "
                      f"rw [show {src}.pc = {pc[i]} from rfl]; rfl")
            d = f"invoke{i}"
            left = fuel - lengths[target]
            caller += [f"let {d} := {{write {src} 1 {link} with pc := {hex(pc[target])}}}",
                       step(i,d,ev),
                       f"let {t} := {name}Effect {d} {link}",
                       f"rw [show drive {tick} 0 {fuel} {d} = drive {tick} 0 {left} {t} from "
                       f"{name}_segment {d} {link} (by unfold addr; rw [show read {d} 1 = {link} from rfl]; rfl) rfl {left}]",
                       f"have v{i} : read {t} 10 = {name} {value} := by",
                       f"  rw [show read {t} 10 = {name} (read {d} 10) from {name}_result {d} {link},",
                       f"      show read {d} 10 = {value} from {fact}]"]
            src, value, fact, fuel = t, f"({name} {value})", f"v{i}", left
            continue
        else:
            need(i == release or (ins.op in IMM and ins.args[:2] == (10,10)))
            rhs = alu(ins,lambda reg:f"(read {src} {reg})")
            state = f"{L.fall(i)} (write {src} {ins.args[0]} ({rhs}))"
        caller += [f"let {t} := {state}",step(i,t,ev)]
        if ins.op in IMM and ins.args[0] == 10:
            new = f"(mask ({alu(ins,lambda _:value)}))"
            caller += [f"have v{i} : read {t} 10 = {new} := by",
                       f"  change mask (mask ({rhs})) = _",
                       f"  rw [mask_mask, show read {src} 10 = {value} from {fact}]"]
            value, fact = new, f"v{i}"
        src = t

    need(fuel == 1)
    width = f" {L.widths[path[-1]]}" if L.c else ""
    caller += [f"let u := {{{src} with pc := 0}}",step(path[-1],"u",f"exact {pre}ret_zero {src}{width} rfl"),
               f"have hx : read u 10 = call x := {fact}",
               "have hs : read u 2 = read a 2 := by",
               f"  change mask (mask (addImm (read b 2) (Int.ofNat {size}))) = read s 2",
               f"  rw [low, raiseSP p {size} bound, sp]",
               "have fr : frame u = frame a := by",
               "  unfold frame; rw [List.map_cons, List.map_cons, hs]; rfl",
               "rw [← hx, show frame (enter image.entry x y z s) = frame u from fr.symm]",
               "rfl"]
    return "".join(contracts) + f"""def call (x : Nat) := {value}

/-- p is the address of the private frame after allocation. -/
theorem call_correct (x y z p : Nat) (s : State) (m : List Byte)
    (sp : read s 2 = p+{size}) (bound : p+{size} < modulus)
    (slot : StackSlot s (p+{off}) m) :
    Total ({pre}machine image) (enter image.entry x y z s) (call x) m
      ((s.events ++ [Event.store (p+{off}) 4 0]) ++ [Event.load (p+{off}) 4]) := by
{block(caller)}

/-- A frame wholly in RAM suffices. The result describes every modified byte. -/
theorem call_in_bounds (x y z p : Nat) (s : State)
    (sp : read s 2 = p+{size}) (bound : p+{size} < modulus)
    (fits : p+{size} ≤ s.memory.length) :
    let mem := Stride.put s.memory (p+{off}) 4 0
    Total ({pre}machine image) (enter image.entry x y z s) (call x) mem
      ((s.events ++ [Event.store (p+{off}) 4 0]) ++ [Event.load (p+{off}) 4]) ∧
    ∀ i, i < p+{off} ∨ p+{off}+4 ≤ i → mem[i]? = s.memory[i]? := by
  have ok : Stride.Fits s.memory.length 4 (p+{off}) := by unfold Stride.Fits; omega
  exact ⟨call_correct x y z p s _ sp bound (StackSlot.of_fits s _ ok),
    fun i => StackSlot.frame s _ i ok⟩

"""
