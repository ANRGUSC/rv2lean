"""Factor a reducible CFG into a DAG of checked functions and ranked loops.

Structural analysis with optional counted-loop certificates. Each block has two continuations, the
ordinary exit and the enclosing loop header. Calls compose a third, separately
certified function whose ordinary exit is the link address.
"""
from dataclasses import dataclass
import re

from analysis import writes, LOADS, STORES, CLOBBER
from cfg import BRANCH, CFG, RETURN


def measure(rank):
    """The same expression for the checker. `Flow.chain` also reads memory."""
    if rank.startswith("Flow.chain "):
        return f"(Flow.Layout.Measure.chain {rank[11:].removesuffix(' v')})"
    return f"(Flow.Layout.Measure.regs {operands(rank)})"


class Unsupported(Exception):
    pass


@dataclass
class Fragment:
    fn: str
    proof: str
    domain: str = ""
    check: str = ""


def operands(expr):
    """Factor out the (at most two) register reads. Lean checks the factorization."""
    regs = list(dict.fromkeys(re.findall(r"v\.get (\d+)", expr)))
    if len(regs) > 2:
        raise Unsupported("more than two operands")
    names = dict(zip(regs, "xy"))
    body = re.sub(r"v\.get (\d+)", lambda m: names[m[1]], expr)
    args = list(names.values()) + ["_"] * (2-len(regs))
    regs += ["0"] * (2-len(regs))
    return f"{regs[0]} {regs[1]} (fun {args[0]} {args[1]} => {body})"


@dataclass
class Region:
    head: int
    latches: list
    nodes: set
    exits: set
    stop: int | None
    tails: set
    split: bool = False


def regions(g, explore=False, prune=False, split=False):
    """Group natural back edges by header. Keep the CFG's per-latch report.
    With `split`, an inner loop may have exits without a common continuation."""
    if len(g.feedback) != len(g.loops):
        raise Unsupported("irreducible cycle")
    by_head = {}
    for loop in g.loops:
        area = by_head.setdefault(loop.head, Region(loop.head, [], set(), set(), None, set()))
        area.nodes.update(loop.nodes)
        area.latches.append(loop.latch)
    for area in by_head.values():
        area.exits = {j for i in area.nodes for j in g.succ[i] if j not in area.nodes}
        if prune:
            live = {j for j in area.exits if g.pc[j] not in g.refused}
            if live:
                area.exits = live
        if not area.exits:
            if explore:
                continue
            raise Unsupported("loop without exit")
        if len(area.exits) == 1:
            area.stop = next(iter(area.exits))
            continue
        # A break and the normal exit can perform different cleanup on the
        # way to the same continuation. Include those paths in the body,
        # but exclude cleanup writes from induction-variable discovery.
        paths = []
        for start in sorted(area.exits):
            path, seen, i = [], set(), start
            while i not in seen and i not in area.nodes:
                path.append(i)
                seen.add(i)
                if len(g.succ[i]) != 1 or i in by_head:
                    break
                i = next(iter(g.succ[i]))
            paths.append(path)
        common = set(paths[0]).intersection(*paths[1:])
        if common:
            area.stop = next(i for i in paths[0] if i in common)
            for path in paths:
                area.tails.update(path[:path.index(area.stop)])
        elif any(area.nodes < parent.nodes for parent in by_head.values()):
            if not split:
                raise Unsupported("inner exits require a common continuation")
            area.split = True
        # Without a join, each outermost exit runs to the function's link.
    return by_head


def progress(graph, loop):
    """A scan may exit on data instead of comparing its moving pointer.
    Propose a potential only when every latch traverses a monotone update.
    The actual decrease is still checked, including across calls and wrap."""
    choices = []
    for reg in range(1,32):
        sites = [j for j in sorted(loop.nodes) if reg in writes(graph.ops[j])]
        if not sites or not all(any(graph.dominates(j, k) for j in sites) for k in loop.latches):
            continue
        if reg in CLOBBER and graph.calls.keys() & loop.nodes:
            continue
        ops = [graph.ops[j] for j in sites]
        if any(op.args[1] != reg for op in ops):
            continue
        if all(op.op == "srli" and op.args[2] > 0 for op in ops):
            choices.append((0,reg,f"v.get {reg}"))
        elif all(op.op == "addi" and op.args[2] < 0 for op in ops):
            choices.append((1,reg,f"v.get {reg}"))
        elif all(op.op == "addi" and op.args[2] > 0 for op in ops):
            choices.append((2,reg,f"4294967295 - v.get {reg}"))
    return min(choices)[2] if choices else None


def variant(graph, loop, auto=False):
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
            updates = [graph.ops[j] for j in sites]
            if not updates or any(op.op != "addi" or op.args[1] != cursor for op in updates):
                continue
            delta = updates[0].args[2]
            if any(op.args[2] * delta <= 0 for op in updates):
                continue
            first, last = (cursor, bound) if delta > 0 else (bound, cursor)
            if graph.ops[i].op in ("blt", "bge"):
                # A bound may be reloaded from a spill after arriving at
                # the header. Use a fixed signed endpoint in that case.
                if any(bound in writes(graph.ops[k]) for k in loop.nodes):
                    expr = (f"(2147483647 - signed32 (v.get {cursor})).toNat" if delta > 0
                            else f"(signed32 (v.get {cursor}) + 2147483648).toNat")
                else:
                    expr = f"(signed32 (v.get {last}) - signed32 (v.get {first})).toNat"
            elif (graph.ops[i].op in ("beq", "bne") and
                  ((graph.index[graph.pc[i]+graph.ops[i].args[2]] in loop.exits) ==
                   (graph.ops[i].op == "beq")) and
                  all(graph.dominates(i, j) for j in sites)):
                # Test before updating. Reaching the exit value on a back
                # edge must have rank zero, including the final 1 -> 0.
                expr = (f"v.get {last}" if first == 0 else
                        f"mask (modulus + v.get {last} - v.get {first})")
            else:
                # With a post-test equality loop, distance zero may mean a
                # full turn around the word space. Subtract one before mask.
                expr = f"mask (modulus + v.get {last} - v.get {first} - 1)"
            covered = all(any(graph.dominates(j, latch) for j in sites) for latch in loop.latches)
            candidates.append((not covered, i, expr))
    if not candidates:
        if auto:
            rank = progress(graph, loop)
            if rank:
                return rank
        raise Unsupported("no affine exit counter")
    return min(candidates)[2]


def address(pc):
    return hex(pc) if isinstance(pc, int) else pc


def extract(graph, widths, compressed, alu, cond, lit, report, auto=False, export=False):
    try:
        return Compiler(graph, widths, compressed, alu, cond, lit, auto, export,
                        bool((report or {}).get("sparse"))).emit(report)
    except (Unsupported, RecursionError) as error:
        if report is not None:
            report["flow_skipped"] = str(error)
        return ""


def counted_block(ops,alu):
    """Recognize straight countdown latches. Lean checks definitional equality
    with the entire emitted body, including operand order and address modes."""
    if len(ops) not in (4,5,6) or not all(ops):
        return None
    last = len(ops)==6 and ops[2].op=="addi" and ops[2].args[2]==-1
    dec,inc,branch = (ops[2],ops[3],ops[-1]) if last else ops[-3:]
    if (dec.op,inc.op,branch.op)!=("addi","addi","bne"):
        return None
    n,_,_ = dec.args
    p,_,stride = inc.args
    if (not n or not p or p==n or dec.args!=(n,n,-1) or inc.args[1]!=p
            or branch.args!=(n,0,-4*(len(ops)-1))):
        return None
    first = ops[0]
    if len(ops)==4 and first.op in STORES:
        width = STORES[first.op]
        base,src,offset = first.args
        if base!=p or offset or stride<width:
            return None
        prefix = ("fill" if width==stride==1 else
                  f"stridedFill {width} {stride} (by decide) (by decide)")
        cert = f"{prefix} {p} {n} {src} (by decide) (by decide) (by decide)"
    elif len(ops)>=5 and first.op in LOADS:
        width = LOADS[first.op]
        t,base,offset = first.args
        if offset or stride<width:
            return None
        if len(ops)==5:
            op = ops[1]
            if first.op in ("lb","lh") or base!=p or op.op not in ("add","xor","and","or","mul","sub"):
                return None
            a = op.args[0]
            if op.args!=(a,a,t):
                return None
            expr = alu(op,lambda r:"x" if r==a else "y")
            cert = f"fold {p} {n} {t} {a} {width} {stride} (fun x y => {expr})"
        else:
            a = base
            store,advance = ops[1],ops[4 if last else 2]
            if (STORES.get(store.op)!=width or store.args!=(p,t,0)
                    or advance.op!="addi" or advance.args!=(a,a,stride)):
                return None
            ext = {"lb":"(fun z => unsigned (sext 8 z))","lh":"(fun z => unsigned (sext 16 z))"}.get(first.op,"id")
            cert = f"copy {p} {n} {t} {a} {width} {stride} {ext} {str(last).lower()}"
        if len({0,p,n,t,a})!=5:
            return None
        cert += " (by unfold Flow.Layout.Distinct; decide) (by decide)"
    else:
        return None
    return f"v.get {n}", "Flow.Layout.Cert."+cert


class Compiler:
    def __init__(self, graph, widths, compressed, alu, cond, lit, auto=False, export=False, sparse=False):
        self.auto, self.parameter = auto, False
        self.explore = isinstance(graph.refused, dict)
        self.cuts = {}
        self.contracts = {}
        self.g, self.w, self.c = graph, widths, compressed
        self.op, self.addr = graph.ops, graph.pc
        self.alu, self.cond, self.lit = alu, cond, lit
        self.lines, self.memo, self.visiting, self.functions = [], {}, set(), {}
        self.ranks, self.regions = {}, {}
        self.preview = None
        self.acyclic = not export and not self.explore and not graph.feedback and not (graph.indirect.keys() & graph.reachable) and all(
            i not in graph.calls and writes(graph.ops[i]) <= CLOBBER - {1} for i in graph.order)
        self.isa = "C." if compressed else ""
        self.link_type = "Sparse.Linked" if sparse else "Flow.Linked"
        self.export = export
        self.linked = export or bool(graph.callbacks)
        self.callbacks = set()
        context = "Component" if export else "Linked"
        self.env = f" (_env : Flow.{context} image)" if self.linked else ""
        self.tick = "_env.tick" if self.linked else f"{self.isa}dispatch image.base blocks"
        self.via = "(_env.atI checked)" if self.linked else "Flow.atC" if compressed else "Flow.atI"

        if sparse:
            self.isa = "Sparse."
            if self.linked:
                self.env = " (_env : Sparse.Linked image)"
                self.via = "(_env.atI checked mapped)"
            else:
                self.tick = "Sparse.dispatch image.locations blocks"
                self.via = "Sparse.atI"
        self.via += " (by decide)"

    def ref(self, name, args=""):
        params = (" _env" if self.linked else "") + args
        return f"({name}{params})" if params else name

    def define(self, label, pc, end, back, expr, proof, domain="", check="", heads=()):
        name = f"{label}_{pc:x}_{len(self.lines)}"
        binder = self.env + (" (_link : Nat)" if self.parameter else "")
        aligned = " (_aligned : _link % 4 = 0)" if self.parameter else ""
        ref = lambda n: self.ref(n," _link" if self.parameter else "")
        # Fragments inside a split loop take its next pass as a parameter.
        heads = [h for h in heads if re.search(rf"_k_{self.addr[h[0]]:x}\b",expr)]
        if heads:
            return self.define_pass(name,binder,aligned,pc,end,back,expr,proof,check,heads)
        if self.preview is not None:
            self.preview.append(f"def {name}{binder} : Flow.Fn := {expr}\n"
                                f"def layout_{name}{binder} : Flow.Layout.Cert {ref(name)} := {check}\n")
        self.lines.append(f"""def {name}{binder} : Flow.Fn :=
  {expr}

theorem {name}_sound{binder}{aligned} : Flow.Sound ({self.tick})
    {pc:#x} {address(end)} {address(back)} {ref(name)} := by
  unfold {name}
  {proof}
""")
        if self.acyclic:
            self.lines[-1] += f"""
def {name}_domain : Flow.Domain {name} := by
  unfold {name}
  exact {domain}
"""
        else:
            self.lines[-1] += f"""
def layout_{name}{binder} : Flow.Layout.Cert {ref(name)} :=
  {check}
"""
        if self.auto and label == "loop":
            cert = ref("layout_"+name)
            self.lines[-1] += f"""
/-- A register outside the computed write set is invariant across any
    number of successful iterations, including nested calls and exits. -/
theorem {name}_invariant{binder} {{v w : Flow.Values}} {{b : Bool}}
    (h : {ref(name)} v = some (w,b)) (r : Reg)
    (stable : {cert}.effect.stable r = true) : w.get r = v.get r :=
  {cert}.effect.keep h r stable
"""
        proof_ref = self.ref(name+"_sound"," _link _aligned" if self.parameter else "")
        return Fragment(ref(name), proof_ref, name + "_domain", ref("layout_" + name))

    def define_pass(self, name, binder, aligned, pc, end, back, expr, proof, check, heads):
        at = [f"{self.addr[i]:x}" for i,_,_ in heads]
        fns = "".join(f" (_k_{x} : Flow.Fn)" for x in at)
        sounds = "".join(f" (_k_{x} : Flow.Fn) (_s_{x} : Flow.Sound ({self.tick}) 0x{x} {e} {b} _k_{x})"
                         for x,(_,e,b) in zip(at,heads))
        certs = "".join(f" (_k_{x} : Flow.Fn) (_c_{x} : Flow.Layout.Cert _k_{x})" for x in at)
        link = " _link" if self.parameter else ""
        fn = self.ref(name,link+"".join(f" _k_{x}" for x in at))
        layout = f"def layout_{name}{binder}{certs} : Flow.Layout.Cert {fn} :="
        if self.preview is not None:
            self.preview.append(f"def {name}{binder}{fns} : Flow.Fn := {expr}\n{layout} {check}\n")
        self.lines.append(f"""def {name}{binder}{fns} : Flow.Fn :=
  {expr}

theorem {name}_sound{binder}{aligned}{sounds} : Flow.Sound ({self.tick})
    {pc:#x} {address(end)} {address(back)} {fn} := by
  unfold {name}
  {proof}

{layout}
  {check}
""")
        return Fragment(fn, self.ref(name+"_sound",link+(" _aligned" if self.parameter else "")+"".join(f" _k_{x} _s_{x}" for x in at)),
                        name+"_domain", self.ref("layout_"+name,link+"".join(f" _k_{x} _c_{x}" for x in at)))

    def emit(self, report):
        # The all-path acyclic domain need not be inhabited. When requested,
        # use the layout checker and a separate witness even on short blocks.
        if (report or {}).get("witnessed"):
            self.acyclic = False
        self.paged = (report or {}).get("paged",False)
        self.reentries = (report or {}).get("reentries",0)
        self.alternate = set((report or {}).get("alternate_returns",()))
        # A bulk write forgets destination contents. Keep precise forwarding
        # on ordinary refinement and callback attempts that may need them.
        self.bulk = (not self.linked and (report or {}).get("expanded") and
                     (not report.get("refine") or report.get("rescue")=="wide"
                      or report.get("extended_check")))
        self.find_bulk = bool(report and report.get("rescue")=="deep" and not self.bulk)
        self.has_bulk = False
        self.prefer_counters = bool((report or {}).get("witnessed"))
        self.rank_solver = bool((report or {}).get("rank_solver"))
        self.incoming = (report or {}).pop("_incoming",None)
        self.samples = (report or {}).pop("_samples",None)
        self.unknown = (report or {}).pop("_unknown",{})
        self.links = (report or {}).pop("_links",{})
        # Screen larger witness obligations before building instruction proofs.
        # Keep tiny or acyclic first-pass programs on the direct path.
        if not self.linked and report:
            if (report.get("expanded") or (report.get("_prepared") and self.auto
                    and not self.acyclic and not self.c and len(self.op)>=40)):
                self.preview = []
            if report.get("expanded") or report.get("indexed"):
                self.via = "Sparse.Tree.atI mapped rfl"
        if self.export:
            self.parameter = True
            main = self.function(self.g.entry, "_link")
        else:
            main = self.function(self.g.entry, 0)
        if self.preview is not None:
            report["_preview"] = "\n".join(self.preview) + f"""
def layoutCheck : Flow.Layout.Cert {main.fn} := {main.check}
def accepts (l : Flow.Layout) := layoutCheck.accepts l
"""
        if report is not None:
            if self.has_bulk:
                report["counted_alternative"] = True
            report["flow"] = dict(ranks=self.ranks, functions=len(self.functions),
                                  fragments=len(self.lines))
            if self.explore:
                report["flow"]["blocked"] = self.cuts
            if self.auto:
                report["flow"]["contracts"] = {
                    hex(self.addr[k]) + (f"@{level}" if level else ""): v
                    for (k,level),v in self.contracts.items()}
        fragments = "\n".join(self.lines)
        if self.export:
            return fragments + self.contract("contract", "image.entry", main)
        if self.linked:
            if report is not None:
                report["flow"]["callbacks"] = [hex(pc) for pc in sorted(self.callbacks)]
            return fragments + self.linked_summary(main)
        return fragments + self.closed_summary(main)

    def linked_summary(self, main):
        return f"""
/-- This theorem is conditional on the selected bytes and a verified
    implementation of each callback for the same ambient transition. -/
def structured{self.env} : Flow.Fn := {main.fn}
theorem structured_sound{self.env} :
    Flow.Sound _env.tick image.entry 0 0 (structured _env) := {main.proof}

def layoutCheck{self.env} : Flow.Layout.Cert (structured _env) := {main.check}
def accepts (env : {self.link_type} image) (l : Flow.Layout) := (layoutCheck env).accepts l
def summary (env : {self.link_type} image) (l : Flow.Layout) (ok : accepts env l = true)
    (v : Flow.Values) (h : l.Entry v) := (layoutCheck env).result ok v h

theorem summary_correct (env : {self.link_type} image) (l : Flow.Layout) (ok : accepts env l = true)
    (v : Flow.Values) (h : l.Entry v) :
    Total env.tick (v.atPC image.entry) ((summary env l ok v h).get 10)
      (summary env l ok v h).ram (summary env l ok v h).log :=
  (layoutCheck env).total (structured_sound env) ok v h

theorem summary_frame (env : {self.link_type} image) (l : Flow.Layout) (ok : accepts env l = true)
    (v : Flow.Values) (h : l.Entry v) (i : Nat)
    (sep : Flow.Layout.Outside ((layoutCheck env).writes l) i) :
    (summary env l ok v h).ram[i]? = v.ram[i]? :=
  (layoutCheck env).result_frame ok v h i sep

"""

    def closed_summary(self, main):
        result = f"""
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
        else:
            result += f"""
def layoutCheck : Flow.Layout.Cert structured := {main.check}
def accepts (l : Flow.Layout) := layoutCheck.accepts l

def summary (l : Flow.Layout) (ok : accepts l = true) (v : Flow.Values) (h : l.Entry v) :=
  layoutCheck.result ok v h

theorem summary_correct (l : Flow.Layout) (ok : accepts l = true)
    (v : Flow.Values) (h : l.Entry v) :
    Total ({self.isa}machine image) (v.atPC image.entry)
      ((summary l ok v h).get 10) (summary l ok v h).ram (summary l ok v h).log :=
  layoutCheck.total structured_sound ok v h

"""
        return result

    def contract(self, name, entry, body):
        return f"""def {name}{self.env} : Flow.Contract ({self.tick}) {entry} where
  run _link := {body.fn}
  sound _link _aligned := {body.proof}
  cert _link := {body.check}
"""

    def call(self, entry, link):
        if not self.auto:
            return self.function(entry, link)
        # Depth-indexed contracts form a finite DAG. Running out of
        # specializations is an explicit refusal, never an assumed return.
        depth = sum(i == entry for i,_,_ in self.visiting)
        if self.reentries and depth > self.reentries:
            return self.refuse(self.addr[entry], "recursive specialization exhausted")
        key = entry,depth
        if key not in self.contracts:
            outer = self.parameter
            self.parameter = True
            try:
                body = self.function(entry, "_link")
            finally:
                self.parameter = outer
            pc = self.addr[entry]
            name = f"helper_{pc:x}" + (f"_depth{depth}" if depth else "")
            if self.preview is not None:
                self.preview.append(f"def {name} : Preview where\n  run _link := {body.fn}\n  cert _link := {body.check}\n")
            self.lines.append(self.contract(name,hex(pc),body))
            self.contracts[key] = name
        return self.instantiate(self.ref(self.contracts[key]),link)

    def instantiate(self, name, link):
        aligned = "_aligned" if link == "_link" else "(by decide)"
        return Fragment(f"({name}.run {address(link)})", f"({name}.sound {address(link)} {aligned})",
                        check=f"({name}.cert {address(link)})")

    def function(self, entry, link):
        depth = sum(i == entry for i,_,_ in self.visiting)
        if entry is None or depth > self.reentries:
            raise Unsupported("external or recursive call")
        if (entry, link, depth) in self.functions:
            return self.functions[entry, link, depth]
        graph = self.g if entry == self.g.entry else CFG(self.op, self.addr, entry, self.g.targets, self.g.refused, self.g.callbacks, self.alternate, self.g.cut_edges)
        self.regions[entry] = regions(graph, self.explore, self.samples is not None or bool(graph.callbacks),
                                      bool(self.unknown))
        self.visiting.add((entry, link, depth))
        body = self.region(graph, link, entry, None)
        self.visiting.remove((entry, link, depth))
        self.functions[entry, link, depth] = body
        return body

    def list_measure(self, loop, pc):
        """A register that every sampled repeat replaced by a word it points to."""
        rows, links = self.samples.get(pc,[]), self.links.get(pc,[])
        latches = {self.addr[j] for j in loop.latches}
        edges = [j for j,q in enumerate(self.incoming.get(pc,())) if j and q in latches]
        for off in sorted({self.op[j].args[2] for j in loop.nodes if self.op[j].op == "lw"}):
            for reg in (*range(10,18),*range(1,10),*range(18,32)):
                if edges and reg not in self.unknown.get(pc,()) and all(
                        (rows[j-1][reg]+off & 0xffffffff,rows[j][reg]) in links[j] for j in edges):
                    return f"Flow.chain {reg} ({off}) v"
        return None

    def refuse(self, pc, reason):
        self.cuts[hex(pc)] = reason
        return Fragment(f"(Flow.blocked {pc:#x})", "Flow.Sound.blocked",
                        check=f"(Flow.Layout.Cert.blocked {pc:#x})")

    def region(self, g, link, index, outer, entering=False, heads=()):
        depth = sum(i == g.entry for i,_,_ in self.visiting) if self.reentries else 0
        # Code after an exit cannot reach the head of the loop that it left.
        heads = tuple(h for h in heads if index in self.regions[g.entry][h[0]].nodes)
        key = (g.entry, link, index, outer.head if outer else None, entering, depth, heads)
        if key in self.memo:
            return self.memo[key]
        if not entering and any(index == h[0] for h in heads):
            x = f"{self.addr[index]:x}"
            return Fragment(f"_k_{x}",f"_s_{x}",check=f"_c_{x}")
        if len(self.lines) > (4096 if self.preview is not None else 512):
            raise Unsupported("region budget exceeded")
        if outer:
            if index == outer.head and not entering:
                return Fragment("Flow.again", "Flow.Sound.again", check="Flow.Layout.Cert.again")
            if index == outer.stop:
                return Fragment("Flow.leave", "Flow.Sound.leave", "Flow.Domain.leave", "Flow.Layout.Cert.leave")
            if outer.stop is None and index in outer.exits:
                # The returning path is a complete fragment ending at link.
                # Sequence with leave to make the loop's back edge unreachable.
                epilogue = self.region(g, link, index, None)
                return Fragment(f"(Flow.seq {epilogue.fn} Flow.leave)",
                    f"(Flow.Sound.seq (r := {address(link)}) {epilogue.proof} Flow.Sound.leave)",
                    check=f"(Flow.Layout.Cert.seq {epilogue.check} Flow.Layout.Cert.leave)")
            if self.addr[index] in g.refused:
                return self.refuse(self.addr[index],g.refused[self.addr[index]])
            if index not in outer.nodes and index not in outer.tails:
                raise Unsupported("edge outside region")
        end = self.addr[outer.stop] if outer and outer.stop is not None else link
        back = self.addr[outer.head] if outer else link
        tail = lambda j: self.region(g, link, j, outer, heads=heads)
        pieces = []
        i = index
        while True:
            pc, op = self.addr[i], self.op[i]
            if pc in g.callbacks:
                self.callbacks.add(pc)
                cb = f"(_env.callback {pc:#x})"
                dest = cb+".entry"
                cont = self.addr[i+1] if op.args[0] else link
                pieces.append((self.indirect(i,dest,cb+".aligned"),dest))
                pieces.append((self.instantiate(cb+".code",cont),cont))
                if op.args[0]:
                    rest = tail(i+1)
                elif end == link:
                    rest = Fragment("Flow.leave", "Flow.Sound.leave", check="Flow.Layout.Cert.leave")
                else:
                    raise Unsupported("tail callback inside loop with different exit")
                break
            if pc in g.refused:
                rest = self.refuse(pc, g.refused[pc])
                break
            sub, listed = self.regions[g.entry].get(i), None
            if sub and sub is not outer and all(i != h[0] for h in heads):
                try:
                    rank = variant(g, sub, self.auto)
                except Unsupported:
                    if not self.explore:
                        raise
                    # A traversal of linked data may decrease a pointer or
                    # reach a null link. The actual rank is checked at each latch.
                    cursors = [self.op[j].args[0] for j in sorted(sub.nodes)
                               if self.op[j].op == "lw" and self.op[j].args[0] == self.op[j].args[1]]
                    if self.unknown:
                        rank = None  # decided below from actual repeats
                        listed = self.list_measure(sub,pc)
                    elif self.samples is not None:
                        from deep import infer
                        rank = infer(self.samples.get(pc,[]))
                    else:
                        rank = None
                    if not rank and not cursors and self.incoming is None:
                        rest = self.refuse(pc, "no ranking candidate")
                        break
                    if not rank and cursors:
                        rank = f"v.get {cursors[0]}"
                        if self.unknown:
                            off = next(self.op[j].args[2] for j in sorted(sub.nodes) if self.op[j].op == "lw"
                                       and self.op[j].args[0] == self.op[j].args[1])
                            rank = f"Flow.chain {cursors[0]} ({off}) v"
                latches = {self.addr[j] for j in sub.latches}
                edges = [j for j,q in enumerate((self.incoming or {}).get(pc,())) if j and q in latches]
                if self.incoming is not None and (edges or not rank or not self.unknown):
                    # With complete traces, a loop that never repeated keeps its
                    # static measure. Otherwise a zero rank would forbid repeats.
                    from deep import infer
                    prefer = []
                    if self.prefer_counters:
                        for j in sorted(sub.latches):
                            if self.op[j].op in BRANCH:
                                prefer.extend(self.op[j].args[:2])
                        prefer.extend(range(10,18))
                    rank = infer(self.samples.get(pc,[]),edges,prefer=prefer,skip=self.unknown.get(pc,())) or rank
                    if not rank and self.rank_solver:
                        from ranking import weighted
                        rank = weighted(self.samples.get(pc,[]),edges,self.unknown.get(pc,()))
                    rank = listed or rank
                    if not rank:
                        rest = self.refuse(pc, "no ranking candidate")
                        break
                fill = None
                if (self.bulk or self.find_bulk) and sub.nodes==set(range(i,i+len(sub.nodes))):
                    match = counted_block(self.op[i:i+len(sub.nodes)],self.alu)
                    if match and self.bulk:
                        rank,fill = match
                    elif match:
                        self.has_bulk = True
                self.ranks[hex(pc)] = rank
                if sub.split:
                    # Compile the exits in the surrounding context and let the
                    # head call the loop again.
                    body = self.region(g, link, i, outer, True, heads+((i,address(end),address(back)),))
                    rest = Fragment(f"(Flow.cycle (fun v => {rank}) (fun _k_{pc:x} => {body.fn}))",
                                    f"(Flow.Sound.cycle (fun _k_{pc:x} _s_{pc:x} => {body.proof}))",
                                    check=f"(Flow.Layout.Cert.cycle {measure(rank)} (fun _k_{pc:x} _c_{pc:x} => {body.check}))")
                    break
                body = self.region(g, link, i, sub, True)
                stop = sub.stop
                dest = self.addr[stop] if stop is not None else link
                piece = self.define("loop", pc, dest, dest,
                                    f"Flow.loop (fun v => {rank}) {body.fn}",
                                    f"exact Flow.Sound.iter {body.proof}",
                                    check=fill or (f"Flow.Layout.Cert.loopBy {measure(rank)} {body.check}" if rank.startswith("Flow.chain ")
                                                   else f"Flow.Layout.Cert.loop {operands(rank)} {body.check}"))
                pieces.append((piece, dest))
                rest = tail(stop) if stop is not None else Fragment("Flow.leave", "Flow.Sound.leave", check="Flow.Layout.Cert.leave")
                break
            if op.op in BRANCH:
                dest = g.index[pc + op.args[2]]
                def arm(j):
                    if (pc,g.pc[j]) in g.cut_edges:
                        return self.refuse(g.pc[j],f"omitted edge from {pc:#x}")
                    return tail(j)
                yes, no = arm(dest), arm(i+1)
                test = self.cond(op, lambda r: f"(v.get {r})")
                step = f"(fun _ => {self.via} rfl)"
                if not self.c:
                    state = f"(v.atPC {pc:#x})"
                    branch = f"branchOrTrap {state} {self.lit(op.args[2])}"
                    step = (f"(fun v => {self.via} (by change some (if {test} then "
                            f"{branch} else next {state}) = _; unfold branchOrTrap; "
                            f"rw [show {state}.pc = {pc:#x} from rfl]; rfl))")
                checker = "branch" if self.auto else "fork"
                rest = Fragment(f"(Flow.fork (fun v => {test}) {yes.fn} {no.fn})",
                                f"(Flow.Sound.fork (r := {self.addr[dest]:#x}) (t := {self.addr[i+1]:#x}) "
                                f"(by decide) {step} {yes.proof} {no.proof})",
                                f"(Flow.Domain.fork {yes.domain} {no.domain})",
                                f"(Flow.Layout.Cert.{checker} {operands(test)} {yes.check} {no.check})")
                if self.auto and not self.c:
                    rest.proof = (f"(Flow.Sound.branchNext (off := {self.lit(op.args[2])}) "
                                  f"(r := {self.addr[dest]:#x}) (t := {self.addr[i+1]:#x}) "
                                  f"(by decide) rfl rfl (by decide) (fun _ => {self.via} rfl) "
                                  f"{yes.proof} {no.proof})")
                break
            if op.op == "jalr" and i in g.indirect:
                # Factor the continuation out of the choice. Its proof and
                # checker are shared across all returning callees.
                choices = g.indirect[i]
                if op.args[0]:
                    continuation = self.addr[i+1]
                    select = self.dispatch(i, choices, lambda j: self.call(j, continuation))
                    pieces.append((select, continuation))
                    rest = tail(i+1)
                else:
                    rest = self.dispatch(i, choices, tail)
                break
            if op.op == "jalr":
                if pc in self.alternate:
                    aligned = "_aligned" if link=="_link" else "(by decide)"
                    parts = self.indirect(i,address(link),aligned)
                    pieces.append((parts,link))
                    rest = Fragment("Flow.leave","Flow.Sound.leave",check="Flow.Layout.Cert.leave")
                    break
                if op.args != RETURN:
                    raise Unsupported("indirect call")
                rest = Fragment("Flow.leave", "Flow.Sound.leave", "Flow.Domain.leave", "Flow.Layout.Cert.leave")
                target = "addImm (v.get 1) 0 &&& 0xfffffffe"
                jump = f"C.jumpTo (v.atPC {pc:#x}) {self.w[i]}" if self.c else f"jump (v.atPC {pc:#x})"
                finish = "dsimp only [jump]; rw [ite_eq_left _aligned]; rfl" if self.parameter else "rfl"
                proof = (f"(Flow.Sound.target (by decide) (by intro v h; apply {self.via}; change {jump} 0 "
                         f"({target}) = _; change {target} = {address(link)} at h; rw [h]; {finish}))")
                pieces.append((Fragment(f"(Flow.guardTarget (fun v => {target}) {address(link)})", proof,
                                        "Flow.Domain.target (fun _ => rfl)",
                                        f"(Flow.Layout.Cert.target {address(link)})"), link))
                break
            if op.op == "jal":
                dest = g.index[pc + op.args[1]]
                jump = f"C.jumpTo (v.atPC {pc:#x}) {self.w[i]}" if self.c else f"jump (v.atPC {pc:#x})"
                target = f"unsigned (Int.ofNat {pc:#x} + {self.lit(op.args[1])})"
                piece = Fragment(f"(Flow.assign {op.args[0]} (fun _ => {pc+self.w[i]:#x}))",
                    f"(Flow.Sound.assign (by decide) (fun v => {self.via} (by "
                    f"change {jump} {op.args[0]} ({target}) = _; "
                    f"rw [show {target} = {self.addr[dest]:#x} by decide]; rfl)))",
                    "Flow.Domain.assign (fun _ => rfl) (fun _ _ => rfl)",
                    f"(Flow.Layout.Cert.assign {op.args[0]} 0 0 (fun _ _ => {pc+self.w[i]:#x}))")
                pieces.append((piece, self.addr[dest]))
                if op.args[0]:
                    if op.args[0] != 1 and not (self.alternate and op.args[0]==5):
                        raise Unsupported("non-ABI call")
                    callee = self.call(dest, self.addr[i+1])
                    pieces.append((callee, self.addr[i+1]))
                    rest = tail(i+1)
                else:
                    rest = tail(dest)
                break
            pieces.append((self.data(i), self.addr[i+1]))
            i += 1
            if i in g.leaders or (outer and i == outer.stop) or i in self.regions[g.entry] or len(pieces) >= 12:
                rest = tail(i)
                break
        if self.auto and not self.acyclic and len(pieces)>3 and not entering:
            # All prefix instructions leave normally. Only the last child
            # carries the surrounding loop's back edge.
            rest = self.balanced(pieces,rest)
        else:
            for part, dest in reversed(pieces):
                rest = self.sequence(part, dest, rest)
        result = self.define("body" if entering else "block", self.addr[index], end, back,
                             rest.fn, "exact " + rest.proof, rest.domain, rest.check, heads)
        self.memo[key] = result
        return result

    def balanced(self, pieces, rest):
        if not pieces:
            return rest
        mid = len(pieces)//2
        part,dest = pieces[mid]
        return self.sequence(self.balanced(pieces[:mid],part),dest,
                             self.balanced(pieces[mid+1:],rest))

    def sequence(self, part, dest, rest):
        return Fragment(f"(Flow.seq {part.fn}\n    {rest.fn})",
                        f"(Flow.Sound.seq (r := {address(dest)}) {part.proof}\n    {rest.proof})",
                        f"({part.domain}\n    {rest.domain})" if self.acyclic else "",
                        f"(Flow.Layout.Cert.seq {part.check}\n    {rest.check})" if not self.acyclic else "")

    def dispatch(self, i, choices, continuation):
        """A balanced decision tree, with an equality guard even at a singleton leaf."""
        if len(choices) == 1:
            j, = choices
            return self.sequence(self.indirect(i,hex(self.addr[j])), self.addr[j], continuation(j))
        mid = len(choices)//2
        left = self.dispatch(i, choices[:mid], continuation)
        right = self.dispatch(i, choices[mid:], continuation)
        test = f"({self.effective(i)}) < {self.addr[choices[mid]]:#x}"
        return Fragment(f"(Flow.fork (fun v => {test}) {left.fn} {right.fn})",
                        f"(Flow.Sound.select {left.proof} {right.proof})",
                        check=f"(Flow.Layout.Cert.fork {operands(test)} {left.check} {right.check})")

    def effective(self, i):
        _, src, off = self.op[i].args
        return f"addImm (v.get {src}) {self.lit(off)} &&& 0xfffffffe"

    def indirect(self, i, dest, aligned=None):
        pc = self.addr[i]
        finish = f"dsimp only [jump]; rw [ite_eq_left {aligned}]; rfl" if aligned else "rfl"
        d, src, off = self.op[i].args
        eff = self.effective(i)
        return Fragment(
            f"(Flow.seq (Flow.guardTarget (fun v => {eff}) {dest}) "
            f"(Flow.assign {d} (fun _ => {pc+4:#x})))",
            f"(Flow.Sound.indirect (by decide) (by intro v h; apply {self.via}; "
            f"change jump (v.atPC {pc:#x}) {d} ({eff}) = _; change {eff} = {dest} at h; rw [h]; {finish}))",
            check=f"(Flow.Layout.Cert.seq (Flow.Layout.Cert.indirect {src} {self.lit(off)} {dest}) "
                  f"(Flow.Layout.Cert.assign {d} 0 0 (fun _ _ => {pc+4:#x})))")

    def assign(self, d, expr):
        rhs = f"fun v => {expr}" if "v.get" in expr else f"fun _ => {expr}"
        return Fragment(f"(Flow.assign {d} ({rhs}))", f"(Flow.Sound.assign (by decide) (fun _ => {self.via} rfl))",
                        "Flow.Domain.assign (fun _ => rfl) (fun _ _ => rfl)",
                        f"(Flow.Layout.Cert.assign {d} {operands(expr)})")

    def data(self, i):
        op = self.op[i]
        pc = self.addr[i]
        if op.op not in LOADS and op.op not in STORES:
            part = self.assign(op.args[0], self.alu(op, lambda r: f"(v.get {r})", hex(pc)))
            if op.op in ("div", "rem"):
                # The decoder tests for zero outside the write. Move that
                # test into the value expression, preserving both arms.
                s = f"(v.atPC {pc:#x})"
                split = f"(selectReg {s} {op.args[0]} (v.get {op.args[2]} = 0) _ _)"
                if self.c:
                    split = f"(congrArg (C.data {self.w[i]} {s}) {split})"
                part.proof = f"(Flow.Sound.assign (by decide) (fun v => {self.via} {split}))"
            return part
        a, b, off = op.args
        s = f"(v.atPC {pc:#x})"
        if op.op in LOADS:
            kind, n, base = "load", LOADS[op.op], b
            ext = {"lb":"(fun z => unsigned (sext 8 z))","lh":"(fun z => unsigned (sext 16 z))"}.get(op.op,"id")
            check = (f"wordLoad {a} {b} {self.lit(off)}" if op.op == "lw" else
                     f"load {a} {n} {b} {self.lit(off)} {ext}")
            if self.explore and n < 4:
                check = f"narrowLoad {a} {n} {b} {self.lit(off)} {ext} (by decide)"
            if self.samples is not None:
                check = (f"forwardWord {a} {b} {self.lit(off)}" if n==4 else
                         f"byteLoad {a} {n} {b} {self.lit(off)} {ext}")
            fn = f"Flow.load {a} {n} ADDR {ext}"
            act = f"loadResult {s} PTR {n} (fun z => next (write {s} {a} ({ext} z)))"
        else:
            kind, n, base = "store", STORES[op.op], a
            check = f"store {n} {a} {b} {self.lit(off)}"
            if self.samples is not None:
                check = (f"pagedStore {n} {a} {b} {self.lit(off)} (by decide)" if self.paged else
                         f"byteStore {n} {a} {b} {self.lit(off)}")
            fn = f"Flow.store {n} ADDR (fun v => v.get {b})"
            act = f"storeResult {s} PTR {n} (v.get {b})"
        addr = f"addImm (v.get {base}) {self.lit(off)}"
        fn = fn.replace("ADDR", f"(fun v => {addr})")
        act = act.replace("PTR", f"({addr})")
        if self.c:
            act = f"C.data {self.w[i]} {s} ({act})"
        proof = (f"(Flow.Sound.{kind} (by decide) (by intro v x h; apply {self.via}; change {act} = _; "
                 f"unfold {kind}Result; (try dsimp only at h); rw [h]; rfl))")
        if self.auto and not self.c:
            proof = f"(Flow.Sound.{kind}Next (by decide) rfl (fun _ => {self.via} rfl))"
        domain = f"Flow.Domain.{kind} (fun _ => rfl)" + (" (fun _ _ => rfl)" if kind=="load" else "")
        return Fragment(f"({fn})", proof, domain, f"(Flow.Layout.Cert.{check})")
