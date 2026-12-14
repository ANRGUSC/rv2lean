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
    pages = {i-1 for i in sites if code[i].op == "jalr"}

    # Match each callee-saved register to a distinct aligned stack slot.
    # Only reuse it between its own save and restore. Unknown stack
    # accesses, aliased slots and unpaired restores decline this summary.
    saves, loads, saved = {}, {}, {}
    for i in path:
        if code[i].op != "sw":
            continue
        base, r, at = code[i].args
        need(base == 2 and r in {1, 8, 9, *range(18,28)} and r not in saved)
        need(0 <= at <= size-4 and at % 4 == 0 and at not in saved.values())
        matches = [j for j in path if op(j) == ("lw",(r,2,at))]
        need(len(matches) == 1 and i < min(sites + list(pages)) and sites[-1] < matches[0] < release)
        saved[r], saves[i], loads[matches[0]] = at, r, r
    need(1 in saved and len(loads) == sum(code[i].op == "lw" for i in path))
    multi = len(saved) > 1
    if not multi:
        # Keep the existing single-slot theorem signature for clients.
        spill, reload, off = next(iter(saves)), next(iter(loads)), saved[1]
    positions = list(saves)
    memory = "s.memory"
    log = "s.events"
    bounds, proofs = [], []
    prev_slot = None
    env = {0: ("0","rfl"), 10: ("(mask x)","rfl")}
    live = set()
    # Preserve a0 through each register write after the last call. A
    # single definitional equality here can expand the whole expression.
    tail = []

    def data(i, src, expr):
        return f"C.data {L.widths[i]} {src} ({expr})" if L.c else expr

    def step(i, state, ev="rfl"):
        return f"rw [{L.advance(i,state,ev)}]"

    fuel = len(path) + sum(lengths[graph.calls[i]] for i in sites)
    caller = ["let a := enter image.entry x y z s",
              f"let b := {L.fall(start)} (write a 2 (addImm (read a 2) (-{size})))",
              "have low : read b 2 = p := by",
              f"  change mask (mask (addImm (read s 2) (-Int.ofNat {size}))) = p",
              f"  rw [sp, shiftSP _ {size} (by omega) bound, Nat.add_sub_cancel]"]
    if not multi:
        caller += [f"have ok : p + {off} < modulus := by omega"]
    caller += [f"refine ⟨{fuel}, ?_⟩", f"rw [{pre}specialize checked]", step(start,"b")]
    fuel -= 1
    src, value, fact = "b", "(mask x)", "rfl"
    for i in path[1:-1]:
        ins = code[i]
        t = f"t{i}"
        fuel -= 1
        ev = "rfl"
        if multi and i in saves:
            r = saves[i]
            at = saved[r]
            live.add(r)
            v = "0" if r == 1 else f"(read s {r})"
            prev = "s.memory" if prev_slot is None else f"m{prev_slot}"
            length = f"; rw [len{prev_slot}]" if prev_slot is not None else ""
            bounds += [f"have ok{i} : Stride.Fits {prev}.length 4 (p+{at}) := by",
                       f"  unfold Stride.Fits{length}; omega",
                       f"let m{i} := Stride.put {prev} (p+{at}) 4 {v}",
                       f"have len{i} : m{i}.length = s.memory.length := by",
                       f"  unfold m{i}; rw [Stride.length_put{', len'+str(prev_slot) if prev_slot is not None else ''}]"]
            proofs += [f"have limit{r} : p+{at} < modulus := by omega"]
            if i == positions[-1]:
                frame_bounds = bounds[:-2]  # The frame proof needs no final length.
            prev_slot = i
            memory = f"(Stride.put {memory} (p+{at}) 4 {v})"
            event = f"Event.store (p+{at}) 4 {v}"
            log = f"({log} ++ [{event}])"
            state = f"{{{L.fall(i)} {src} with memory := m{i}, events := {src}.events ++ [{event}]}}"
            store = data(i,src,f"storeResult {src} (addr {src} 2 (Int.ofNat {at})) 4 (read {src} {r})")
            ev = (f"change {store} = _; rw [stackAddr {src} p {at} low limit{r}, show read {src} {r} = {v} from rfl]; "
                  f"unfold storeResult; rw [Stride.put_ok (next {src}) {prev} _ 4 {v} rfl ok{i}]; rfl")
        elif multi and i in loads:
            r = loads[i]
            live.remove(r)
            env.pop(r, None)
            at = saved[r]
            v = "0" if r == 1 else f"(read s {r})"
            event = f"Event.load (p+{at}) 4"
            log = f"({log} ++ [{event}])"
            state = f"{{{L.fall(i)} (write {src} {r} {v}) with events := {src}.events ++ [{event}]}}"
            tail.append(f"read_after_other_write {src} {t} {r} {v} 10 (by decide) rfl")
            load = data(i,src,f"loadResult {src} (addr {src} 2 (Int.ofNat {at})) 4 (fun v => next (write {src} {r} v))")
            last = positions[-1]
            proofs += [f"have range{i} : Stride.Fits m{last}.length 4 (p+{at}) := by",
                       f"  unfold Stride.Fits; rw [len{last}]; omega",
                       f"have restore{i} : Stride.fetch m{last} (p+{at}) 4 = {v} := by"]
            for j in reversed(positions):
                proofs += [f"  unfold m{j}"]
                if saves[j] == r:
                    proofs += [f"  rw [StackSlot.restore _ _ _ ok{j}]" + ("; rfl" if r == 1 else "; exact read_mask s _")]
                    break
                proofs += [f"  rw [StackSlot.disjoint _ _ _ (p+{at}) ok{j} (by omega) (by omega)]"]
            ev = (f"change {load} = _; rw [stackAddr {src} p {at} low limit{r}]; unfold loadResult; "
                  f"rw [Stride.fetch_ok {src} m{last} _ 4 rfl range{i}, restore{i}]; rfl")
        elif not multi and i == spill:
            state = f"{{{L.fall(i)} {src} with memory := m, events := s.events ++ [Event.store (p+{off}) 4 0]}}"
            store = data(i,src,f"storeResult {src} (addr {src} 2 (Int.ofNat {off})) 4 (read {src} 1)")
            ev = (f"change {store} = _; rw [stackAddr {src} p {off} low ok, show read {src} 1 = 0 from rfl]; "
                  f"unfold storeResult; rw [slot.spillAt {src} rfl]; rfl")
        elif not multi and i == reload:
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
            env[10] = value, fact
            continue
        else:
            if multi and i != release:
                dst = ins.args[0]
                need(ins.op in PURE and (dst == 10 or (dst in live and dst != 1)))
                rhs = alu(ins, lambda reg:f"(read {src} {reg})")
                new = f"(mask ({alu(ins,lambda reg:env[reg][0])}))"
                need(len(new) <= 4096)
                regs = ins.args[1:2] if ins.op in IMM else ins.args[1:]
                equations = [f"show read {src} {r} = {env[r][0]} from {env[r][1]}" for r in dict.fromkeys(regs)]
                state = f"{L.fall(i)} (write {src} {dst} ({rhs}))"
                caller += [f"let {t} := {state}",step(i,t),
                           f"have v{i} : read {t} {dst} = {new} := by",
                           f"  change mask (mask ({rhs})) = _",
                           "  rw [mask_mask, " + ", ".join(equations) + "]"]
                if i > sites[-1]:
                    if dst == 10:
                        tail.clear()
                    else:
                        tail.append(f"read_after_other_write {src} {t} {dst} ({rhs}) 10 (by decide) rfl")
                env[dst] = new, f"v{i}"
                value, fact = env[10]
                src = t
                continue
            need(i == release or (ins.op in IMM and ins.args[:2] == (10,10)))
            rhs = alu(ins,lambda reg:f"(read {src} {reg})")
            state = f"{L.fall(i)} (write {src} {ins.args[0]} ({rhs}))"
        if multi and i == release:
            tail.append(f"read_after_other_write {src} {t} 2 ({rhs}) 10 (by decide) rfl")
        caller += [f"let {t} := {state}",step(i,t,ev)]
        if ins.op in IMM and ins.args[0] == 10:
            new = f"(mask ({alu(ins,lambda _:value)}))"
            caller += [f"have v{i} : read {t} 10 = {new} := by",
                       f"  change mask (mask ({rhs})) = _",
                       f"  rw [mask_mask, show read {src} 10 = {value} from {fact}]"]
            value, fact = new, f"v{i}"
        src = t

    need(fuel == 1)
    if multi:
        tail.append(f"read_same_regs {src} u 10 rfl")
        fact = "by\n    rw [" + ",\n        ".join(reversed(tail)) + f"]\n    exact {fact}"
    width = f" {L.widths[path[-1]]}" if L.c else ""
    caller += [f"let u := {{{src} with pc := 0}}",step(path[-1],"u",f"exact {pre}ret_zero {src}{width} rfl"),
               f"have hx : read u 10 = call x := {fact}",
               "have hs : read u 2 = read a 2 := by",
               f"  change mask (mask (addImm (read b 2) (Int.ofNat {size}))) = read s 2",
               f"  rw [low, raiseSP p {size} bound, sp]",
               "have fr : frame u = frame a := by"]
    if multi:
        preserved = sorted(set(saved)-{1})
        caller += [f"  have h{r} : read u {r} = read a {r} := by change mask (mask (read s {r})) = read s {r}; rw [mask_mask, read_mask]" for r in preserved] + [
            "  simp only [frame, List.map_cons, List.map_nil, hs, " + ", ".join(f"h{r}" for r in preserved) + "]",
            "  rfl"]
    else:
        caller += ["  unfold frame; rw [List.map_cons, List.map_cons, hs]; rfl"]
    caller += ["rw [← hx, show frame (enter image.entry x y z s) = frame u from fr.symm]", "rfl"]
    if multi:
        outside = [f"  rw [StackSlot.outside _ _ _ i ok{i} (by omega)]" for i in reversed(positions)]
        caller = bounds + proofs + caller
        return "".join(contracts) + f"""def call (x : Nat) := {value}

def callMemory (p : Nat) (s : State) := {memory}
def callEvents (p : Nat) (s : State) := {log}

/-- Each live spill is restored from the caller's private frame. -/
theorem call_correct (x y z p : Nat) (s : State)
    (sp : read s 2 = p+{size}) (bound : p+{size} < modulus)
    (fits : p+{size} ≤ s.memory.length) :
    Total ({pre}machine image) (enter image.entry x y z s) (call x)
      (callMemory p s) (callEvents p s) := by
{block(caller)}

/-- The caller leaves memory outside the allocated frame untouched. -/
theorem call_in_bounds (x y z p : Nat) (s : State)
    (sp : read s 2 = p+{size}) (bound : p+{size} < modulus)
    (fits : p+{size} ≤ s.memory.length) :
    Total ({pre}machine image) (enter image.entry x y z s) (call x)
      (callMemory p s) (callEvents p s) ∧
    ∀ i, i < p ∨ p+{size} ≤ i → (callMemory p s)[i]? = s.memory[i]? := by
  refine ⟨call_correct x y z p s sp bound fits, ?_⟩
  intro i away
{block(frame_bounds)}
  change m{positions[-1]}[i]? = _
  unfold {" ".join("m"+str(j) for j in reversed(positions))}
{chr(10).join(outside)}

"""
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
