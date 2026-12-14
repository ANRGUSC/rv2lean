"""Factor a reducible CFG into a DAG of checked functions and ranked loops.

No instruction or symbol templates. Each block has two continuations, the
ordinary exit and the enclosing loop header. Calls compose a third, separately
certified function whose ordinary exit is the link address.
"""
from dataclasses import dataclass

from analysis import writes, LOADS, STORES, CLOBBER
from cfg import BRANCH, CFG, RETURN


class Unsupported(Exception):
    pass


@dataclass
class Fragment:
    fn: str
    proof: str
    domain: str = ""


def variant(graph, loop):
    """Prefer the branch's moving argument over other affine addresses.
    The hypothesized distance is checked at *every* traversal of a back edge.
    This includes paths returning from inner loops and calls.
    """
    candidates = []
    for i in sorted(loop.nodes):
        if graph.ops[i].op not in BRANCH or not (graph.succ[i] & loop.exits):
            continue
        a, b, _ = graph.ops[i].args
        for cursor, bound in ((a, b), (b, a)):
            sites = [j for j in loop.nodes if cursor in writes(graph.ops[j])]
            if len(sites) != 1:
                continue
            j = sites[0]
            op = graph.ops[j]
            if op.op != "addi" or op.args[1] != cursor or not op.args[2]:
                continue
            delta = op.args[2]
            first, last = (cursor, bound) if delta > 0 else (bound, cursor)
            if graph.ops[i].op in ("blt", "bge"):
                # A bound may be reloaded from a spill after arriving at
                # the header. Use a fixed signed endpoint in that case.
                if any(bound in writes(graph.ops[k]) for k in loop.nodes):
                    expr = (f"(2147483647 - signed32 (v.get {cursor})).toNat" if delta > 0
                            else f"(signed32 (v.get {cursor}) + 2147483648).toNat")
                else:
                    expr = f"(signed32 (v.get {last}) - signed32 (v.get {first})).toNat"
            else:
                # With a post-test equality loop, distance zero may mean a
                # full turn around the word space. Subtract one before mask.
                expr = f"mask (modulus + v.get {last} - v.get {first} - 1)"
            candidates.append((not graph.dominates(j, loop.latch), i, expr))
    if not candidates:
        raise Unsupported("no affine exit counter")
    return min(candidates)[2]


def extract(graph, widths, compressed, alu, cond, lit, report):
    try:
        return Compiler(graph, widths, compressed, alu, cond, lit).emit(report)
    except (Unsupported, RecursionError) as error:
        if report is not None:
            report["flow_skipped"] = str(error)
        return ""


class Compiler:
    def __init__(self, graph, widths, compressed, alu, cond, lit):
        self.g, self.w, self.c = graph, widths, compressed
        self.op, self.addr = graph.ops, graph.pc
        self.alu, self.cond, self.lit = alu, cond, lit
        self.lines, self.memo, self.visiting, self.functions = [], {}, set(), {}
        self.ranks = {}
        self.acyclic = not graph.feedback and all(
            i not in graph.calls and writes(graph.ops[i]) <= CLOBBER - {1} for i in graph.order)
        self.isa = "C." if compressed else ""
        self.via = "Flow.atC" if compressed else "Flow.atI"

    def define(self, label, pc, end, back, expr, proof, domain=""):
        name = f"{label}_{pc:x}_{len(self.lines)}"
        self.lines.append(f"""def {name} : Flow.Fn :=
  {expr}

theorem {name}_sound : Flow.Sound ({self.isa}dispatch image.base blocks)
    {pc:#x} {end:#x} {back:#x} {name} := by
  unfold {name}
  {proof}
""")
        if self.acyclic:
            self.lines[-1] += f"""
def {name}_domain : Flow.Domain {name} := by
  unfold {name}
  exact {domain}
"""
        return Fragment(name, name + "_sound", name + "_domain")

    def emit(self, report):
        main = self.function(self.g.entry, 0)
        if report is not None:
            report["flow"] = dict(ranks=self.ranks, functions=len(self.functions),
                                  fragments=len(self.lines))
        result = "\n".join(self.lines) + f"""
/-- A partial function on register values, RAM and events. The domain
    checks access bounds, link targets and progress on back edges. -/
def structured : Flow.Fn := {main.fn}

theorem structured_sound : Flow.Sound ({self.isa}machine image) image.entry 0 0 structured := by
  rw [{self.isa}specialize checked]
  exact {main.proof}

theorem structured_returns (v w : Flow.Values) (h : structured v = some (w,false)) :
    ∃ n, drive ({self.isa}machine image) 0 n (v.atPC image.entry) = .returned (w.atPC 0) :=
  structured_sound.returns h

theorem structured_total (v w : Flow.Values) (h : structured v = some (w,false))
    (pres : frame (w.atPC 0) = frame (v.atPC image.entry)) :
    Total ({self.isa}machine image) (v.atPC image.entry) (w.get 10) w.ram w.log :=
  structured_sound.total h pres

"""

        if self.acyclic:
            result += f"""
/-- Sufficient bounds on all paths. This condition depends only on entry
    register values and the RAM size. -/
def entryConditions (regs : Reg → Nat) (size : Nat) := {main.domain}.needs regs size
def transform (v : Flow.Values) (h : entryConditions v.regs v.ram.length) := {main.domain}.result v h

theorem transform_correct (v : Flow.Values) (h : entryConditions v.regs v.ram.length) :
    Total ({self.isa}machine image) (v.atPC image.entry)
      ((transform v h).get 10) (transform v h).ram (transform v h).log :=
  Flow.Domain.total {main.domain} structured_sound v h

"""
        return result

    def function(self, entry, link):
        if entry is None or any(e == entry for e, _ in self.visiting):
            raise Unsupported("external or recursive call")
        if (entry, link) in self.functions:
            return self.functions[entry, link]
        graph = self.g if entry == self.g.entry else CFG(self.op, self.addr, entry)
        if len(graph.feedback) != len(graph.loops) or len({l.head for l in graph.loops}) != len(graph.loops):
            raise Unsupported("irreducible or shared-header cycle")
        if any(len(l.exits) != 1 for l in graph.loops):
            raise Unsupported("loop needs a unique exit")
        self.visiting.add((entry, link))
        body = self.region(graph, link, entry, None)
        self.visiting.remove((entry, link))
        self.functions[entry, link] = body
        return body

    def region(self, g, link, index, outer, entering=False):
        key = (g.entry, link, index, outer.head if outer else None, entering)
        if key in self.memo:
            return self.memo[key]
        if len(self.lines) > 512:
            raise Unsupported("region budget exceeded")
        if outer:
            if index == outer.head and not entering:
                return Fragment("Flow.again", "Flow.Sound.again")
            if index in outer.exits:
                return Fragment("Flow.leave", "Flow.Sound.leave", "Flow.Domain.leave")
            if index not in outer.nodes:
                raise Unsupported("edge outside region")
        end = self.addr[next(iter(outer.exits))] if outer else link
        back = self.addr[outer.head] if outer else link
        tail = lambda j: self.region(g, link, j, outer)
        pieces = []
        i = index
        while True:
            pc, op = self.addr[i], self.op[i]
            sub = next((l for l in g.loops if l.head == i and l != outer), None)
            if sub:
                rank = variant(g, sub)
                self.ranks[hex(pc)] = rank
                body = self.region(g, link, i, sub, True)
                stop = next(iter(sub.exits))
                piece = self.define("loop", pc, self.addr[stop], self.addr[stop],
                                    f"Flow.loop (fun v => {rank}) {body.fn}",
                                    f"exact Flow.Sound.iter {body.proof}")
                pieces.append((piece, self.addr[stop]))
                rest = tail(stop)
                break
            if op.op in BRANCH:
                dest = g.index[pc + op.args[2]]
                yes, no = tail(dest), tail(i+1)
                test = self.cond(op, lambda r: f"(v.get {r})")
                step = f"(fun _ => {self.via} (by decide) rfl)"
                if not self.c:
                    state = f"(v.atPC {pc:#x})"
                    branch = f"branchOrTrap {state} {self.lit(op.args[2])}"
                    step = (f"(fun v => Flow.atI (by decide) (by change some (if {test} then "
                            f"{branch} else next {state}) = _; unfold branchOrTrap; "
                            f"rw [show {state}.pc = {pc:#x} from rfl]; rfl))")
                rest = Fragment(f"(Flow.fork (fun v => {test}) {yes.fn} {no.fn})",
                                f"(Flow.Sound.fork (r := {self.addr[dest]:#x}) (t := {self.addr[i+1]:#x}) "
                                f"(by decide) {step} {yes.proof} {no.proof})",
                                f"(Flow.Domain.fork {yes.domain} {no.domain})")
                break
            if op.op == "jalr":
                if op.args != RETURN:
                    raise Unsupported("indirect call")
                rest = Fragment("Flow.leave", "Flow.Sound.leave", "Flow.Domain.leave")
                target = "addImm (v.get 1) 0 &&& 0xfffffffe"
                jump = f"C.jumpTo (v.atPC {pc:#x}) {self.w[i]}" if self.c else f"jump (v.atPC {pc:#x})"
                proof = (f"(Flow.Sound.target (by decide) (by intro v h; apply {self.via} (by decide); change {jump} 0 "
                         f"({target}) = _; change {target} = {link:#x} at h; rw [h]; rfl))")
                pieces.append((Fragment(f"(Flow.guardTarget (fun v => {target}) {link:#x})", proof,
                                        "Flow.Domain.target (fun _ => rfl)"), link))
                break
            if op.op == "jal":
                dest = g.index[pc + op.args[1]]
                jump = f"C.jumpTo (v.atPC {pc:#x}) {self.w[i]}" if self.c else f"jump (v.atPC {pc:#x})"
                target = f"unsigned (Int.ofNat {pc:#x} + {self.lit(op.args[1])})"
                piece = Fragment(f"(Flow.assign {op.args[0]} (fun _ => {pc+self.w[i]:#x}))",
                    f"(Flow.Sound.assign (by decide) (fun v => {self.via} (by decide) (by "
                    f"change {jump} {op.args[0]} ({target}) = _; "
                    f"rw [show {target} = {self.addr[dest]:#x} by decide]; rfl)))",
                    "Flow.Domain.assign (fun _ => rfl) (fun _ _ => rfl)")
                pieces.append((piece, self.addr[dest]))
                if op.args[0]:
                    if op.args[0] != 1:
                        raise Unsupported("non-ABI call")
                    callee = self.function(dest, self.addr[i+1])
                    pieces.append((callee, self.addr[i+1]))
                    rest = tail(i+1)
                else:
                    rest = tail(dest)
                break
            pieces.append((self.data(i), self.addr[i+1]))
            i += 1
            if i in g.leaders or (outer and i in outer.exits) or i in (l.head for l in g.loops) or len(pieces) >= 12:
                rest = tail(i)
                break
        for part, dest in reversed(pieces):
            rest = Fragment(f"(Flow.seq {part.fn}\n    {rest.fn})",
                            f"(Flow.Sound.seq (r := {dest:#x}) {part.proof}\n    {rest.proof})",
                            f"({part.domain}\n    {rest.domain})" if self.acyclic else "")
        result = self.define("body" if entering else "block", self.addr[index], end, back,
                             rest.fn, "exact " + rest.proof, rest.domain)
        self.memo[key] = result
        return result

    def assign(self, d, expr):
        rhs = f"fun v => {expr}" if "v.get" in expr else f"fun _ => {expr}"
        return Fragment(f"(Flow.assign {d} ({rhs}))", f"(Flow.Sound.assign (by decide) (fun _ => {self.via} (by decide) rfl))",
                        "Flow.Domain.assign (fun _ => rfl) (fun _ _ => rfl)")

    def data(self, i):
        op = self.op[i]
        pc = self.addr[i]
        if op.op in ("div","rem"):
            raise Unsupported("signed division with exception split")
        if op.op not in LOADS and op.op not in STORES:
            return self.assign(op.args[0], self.alu(op, lambda r: f"(v.get {r})", hex(pc)))
        a, b, off = op.args
        s = f"(v.atPC {pc:#x})"
        if op.op in LOADS:
            kind, n, base = "load", LOADS[op.op], b
            ext = {"lb":"(fun z => unsigned (sext 8 z))","lh":"(fun z => unsigned (sext 16 z))"}.get(op.op,"id")
            fn = f"Flow.load {a} {n} ADDR {ext}"
            act = f"loadResult {s} PTR {n} (fun z => next (write {s} {a} ({ext} z)))"
        else:
            kind, n, base = "store", STORES[op.op], a
            fn = f"Flow.store {n} ADDR (fun v => v.get {b})"
            act = f"storeResult {s} PTR {n} (v.get {b})"
        addr = f"addImm (v.get {base}) {self.lit(off)}"
        fn = fn.replace("ADDR", f"(fun v => {addr})")
        act = act.replace("PTR", f"({addr})")
        if self.c:
            act = f"C.data {self.w[i]} {s} ({act})"
        proof = (f"(Flow.Sound.{kind} (by decide) (by intro v x h; apply {self.via} (by decide); change {act} = _; "
                 f"unfold {kind}Result; (try dsimp only at h); rw [h]; rfl))")
        domain = f"Flow.Domain.{kind} (fun _ => rfl)" + (" (fun _ _ => rfl)" if kind=="load" else "")
        return Fragment(f"({fn})", proof, domain)
