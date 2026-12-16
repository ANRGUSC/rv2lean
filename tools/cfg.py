"""Recover per-function control flow. The Lean side checks each proposed edge."""
from collections import defaultdict
from dataclasses import dataclass

BRANCH = {"beq","bne","blt","bge","bltu","bgeu"}
RETURN = (0,1,0)


@dataclass
class Loop:
    head: int
    latch: int
    nodes: set
    exits: set


class CFG:
    def __init__(self, ops, pc, entry, targets=None, refused=(), callbacks=(), alternate=(), cut_edges=()):
        self.cut_edges = cut_edges
        self.callbacks = callbacks
        self.refused = refused
        self.targets, self.indirect = targets or {}, {}
        self.ops, self.pc, self.entry = ops, pc, entry
        self.index = {a:i for i,a in enumerate(pc)}
        self.external = {}
        self.calls, self.succ, self.pred = {}, {}, defaultdict(set)
        for i,ins in enumerate(ops):
            a = ins.args if ins is not None else ()
            if pc[i] in callbacks:
                if a[0]:
                    self.calls[i] = None
                    edges = [i+1]
                else:
                    edges = []
            elif pc[i] in refused:
                edges = []
            elif ins.op in BRANCH:
                edges = [i+1,self.index[pc[i]+a[-1]]]
                if cut_edges:
                    edges = [j for j in edges if (pc[i],pc[j]) not in cut_edges]
            elif ins.op == "jal":
                target = self.index[pc[i]+a[-1]]
                if a[0]:
                    self.calls[i] = target
                    edges = [i+1]
                else:
                    edges = [target]
            elif ins.op == "jalr":
                if pc[i] in self.targets:
                    choices = tuple(self.index[t] for t in self.targets[pc[i]])
                    self.indirect[i] = choices
                    if a[0]:
                        # Only advertise a unique callee when there is one.
                        self.calls[i] = choices[0] if len(choices) == 1 else None
                        edges = [i+1]
                    else:
                        edges = choices
                elif a == RETURN or pc[i] in alternate:
                    edges = []
                else:
                    dest = (pc[i-1]+ops[i-1].args[1]*4096+a[2]) & 0xfffffffe
                    self.calls[i] = self.index.get(dest)
                    if dest not in self.index: self.external[i]=dest
                    edges = [i+1]
            else:
                edges = [i+1]
            if any(e>=len(pc) for e in edges):
                raise ValueError(f"invalid fall-through at {pc[i]:#x}")
            self.succ[i] = set(edges)
            for j in edges: self.pred[j].add(i)
        self.order = self._order()
        self.reachable = set(self.order)
        self._dominators(self.order)
        self.loops = self.discover()
        self.leaders = {entry,*self.calls.values()}
        self.leaders.discard(None)
        for choices in self.indirect.values():
            self.leaders.update(choices)
        for i,edges in self.succ.items():
            if edges != {i+1} or i in self.calls or ops[i].op in BRANCH:
                self.leaders.update(edges)
                if i+1<len(pc): self.leaders.add(i+1)

    def visit(self,start):
        todo,seen = [start],set()
        while todo:
            i=todo.pop()
            if i not in seen:
                seen.add(i)
                todo.extend(self.succ[i])
        return seen

    def _order(self):
        """Iterative DFS. Removing the active-ancestor edges breaks every cycle."""
        active, seen, post, feedback = set(), set(), [], []
        todo = [(self.entry, False)]
        while todo:
            i, closing = todo.pop()
            if closing:
                active.remove(i)
                post.append(i)
            elif i not in seen:
                seen.add(i)
                active.add(i)
                todo.append((i, True))
                for j in sorted(self.succ[i], reverse=True):
                    if j in active:
                        feedback.append((i,j))
                    elif j not in seen:
                        todo.append((j, False))
        self.feedback = sorted(feedback)
        return post[::-1]

    def _dominators(self, order):
        """Intersect predecessor chains in reverse postorder. Store a tree,
        avoiding a quadratic matrix of Python sets for long straight lines.
        """
        position = {i:n for n,i in enumerate(order)}
        parent = {self.entry:self.entry}
        changed = True
        while changed:
            changed = False
            for i in order[1:]:
                ready = iter(p for p in self.pred[i] if p in parent)
                x = next(ready)  # The DFS parent has already been visited.
                for y in ready:
                    while x != y:
                        if position[x] > position[y]:
                            x = parent[x]
                        else:
                            y = parent[y]
                if parent.get(i) != x:
                    parent[i] = x
                    changed = True
        children = defaultdict(list)
        for i in order[1:]:
            children[parent[i]].append(i)
        # A tree ancestor dominates all nodes in its half-open DFS interval.
        self.begin, self.end = {}, {}
        todo = [(self.entry, False)]
        while todo:
            i, closing = todo.pop()
            if closing:
                self.end[i] = len(self.begin)
            else:
                self.begin[i] = len(self.begin)
                todo.append((i, True))
                todo.extend((j, False) for j in children[i])

    def dominates(self, x, y):
        return self.begin[x] <= self.begin[y] < self.end[x]

    def cycles(self):
        """Strongly connected regions including multiple-entry control flow."""
        pending = self.reachable.copy()
        for root in self.order:
            if root not in pending:
                continue
            pending.remove(root)
            component, todo = {root}, [root]
            while todo:
                for p in self.pred[todo.pop()]:
                    if p in pending:
                        pending.remove(p)
                        component.add(p)
                        todo.append(p)
            if len(component) > 1 or root in self.succ[root]:
                yield component

    def discover(self):
        loops = []
        for tail, head in self.feedback:
            if not self.dominates(head, tail):
                continue
            body, todo = {head}, [tail]
            while todo:
                x = todo.pop()
                if x not in body:
                    body.add(x)
                    todo.extend(self.pred[x] & self.reachable)
            exits = {j for i in body for j in self.succ[i] if j not in body}
            loops.append(Loop(head,tail,body,exits))
        return sorted(loops,key=lambda l:(len(l.nodes),l.head))

    def cycle_report(self):
        addr = lambda i: hex(self.pc[i])
        for body in self.cycles():
            entries = [i for i in sorted(body) if i == self.entry or
                       any(j in self.reachable and j not in body for j in self.pred[i])]
            back = [(i,j) for i,j in self.feedback if i in body]
            yield dict(entries=[addr(i) for i in entries],
                       cutpoints=[addr(i) for i in sorted({j for _,j in back})],
                       exits=[addr(i) for i in sorted({j for i in body for j in self.succ[i]} - body)],
                       irreducible=any(not self.dominates(j,i) for i,j in back),
                       feedback_edges=[dict(source=addr(i), target=addr(j),
                                            natural=self.dominates(j,i)) for i,j in back])

    def path_budget(self, branches, max_depth=96, max_paths=64):
        """Prove finiteness of the producer traversal, independent of layout.

        Count syntactic alternatives even when both branch destinations agree.
        Reject every reachable cycle, including irreducible ones. The generated
        proof checks both successors and the maximum number of steps in Lean.
        """
        nodes = self.reachable
        if len(nodes) > max_depth * max_paths:
            return None
        remaining = {i:len(self.succ[i]) for i in nodes}
        todo = [i for i in nodes if not remaining[i]]
        depth, paths = {}, {}
        while todo:
            i = todo.pop()
            depth[i] = 1 + max((depth[j] for j in self.succ[i]), default=0)
            paths[i] = sum(paths[j] for j in self.succ[i]) or 1
            if self.ops[i].op in branches and len(self.succ[i]) == 1:
                paths[i] *= 2
            if depth[i] > max_depth or paths[i] > max_paths:
                return None
            for j in self.pred[i] & nodes:
                remaining[j] -= 1
                if remaining[j] == 0:
                    todo.append(j)
        if len(depth) != len(nodes):
            return None
        return depth[self.entry], paths[self.entry]

    def report(self):
        from analysis import hints, induction, writes, CLOBBER
        addr=lambda i:hex(self.pc[i])
        facts=[]
        for loop in self.loops:
            regs=[(x.args[0],x.args[2]) for i in sorted(loop.nodes)
                  if (x:=self.ops[i]).op=="addi" and x.args[0]==x.args[1] and x.args[2]]
            changed=set().union(*(writes(self.ops[j]) for j in loop.nodes))
            if self.calls.keys() & loop.nodes: changed.update(CLOBBER)
            parents=[p for p in self.loops if loop.nodes < p.nodes]
            stable = set(range(1,32))-changed
            facts.append(dict(invariant_registers=sorted(stable),
                              induction=induction(self,loop,stable),
                              parent_header=addr(parents[0].head) if parents else None,
                              header=addr(loop.head),latch=addr(loop.latch),
                              exits=[addr(j) for j in sorted(loop.exits)],
                              blocks=[addr(j) for j in sorted(loop.nodes&self.leaders)],
                              candidate_strides=regs))
        calls = []
        for i, dest in self.calls.items():
            for target in self.indirect.get(i,(dest,)):
                callee = addr(target) if target is not None else None
                if i in self.external:
                    callee = hex(self.external[i])
                calls.append(dict(site=addr(i),callee=callee,continuation=addr(i+1)))
        return dict(analysis_hints=hints(self),cycle_regions=list(self.cycle_report()),
                    entry=addr(self.entry),blocks=[addr(j) for j in sorted(self.leaders)],
                    calls=calls,loops=facts)
