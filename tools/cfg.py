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
    def __init__(self, ops, pc, entry):
        self.ops, self.pc, self.entry = ops, pc, entry
        self.index = {a:i for i,a in enumerate(pc)}
        self.external = {}
        self.calls, self.succ, self.pred = {}, {}, defaultdict(set)
        for i,ins in enumerate(ops):
            a = ins.args
            if ins.op in BRANCH:
                edges = [i+1,self.index[pc[i]+a[-1]]]
            elif ins.op == "jal":
                target = self.index[pc[i]+a[-1]]
                if a[0]:
                    self.calls[i] = target
                    edges = [i+1]
                else:
                    edges = [target]
            elif ins.op == "jalr":
                if a == RETURN:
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
        self.reachable = self.visit(entry)
        self.loops = self.discover(self.reachable,entry)
        self.leaders = {entry,*self.calls.values()}
        self.leaders.discard(None)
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

    def discover(self, nodes, entry):
        # Dominators on the reachable caller graph. Returning calls are summarized.
        dom = {i:({entry} if i==entry else nodes.copy()) for i in nodes}
        changed = True
        while changed:
            changed=False
            for i in sorted(nodes-{entry}):
                new = {i} | set.intersection(*(dom[p] for p in self.pred[i]&nodes))
                if new!=dom[i]:
                    dom[i]=new
                    changed=True
        loops=[]
        for tail in sorted(nodes):
            for head in self.succ[tail]&dom[tail]:
                body, todo = {head}, [tail]
                while todo:
                    x=todo.pop()
                    if x not in body:
                        body.add(x)
                        todo.extend(self.pred[x]&nodes)
                exits=set().union(*(self.succ[b] for b in body))-body
                loops.append(Loop(head,tail,body,exits))
        return sorted(loops,key=lambda l:(len(l.nodes),l.head))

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
        from analysis import hints, writes, CLOBBER
        addr=lambda i:hex(self.pc[i])
        facts=[]
        for loop in self.loops:
            regs=[(x.args[0],x.args[2]) for i in sorted(loop.nodes)
                  if (x:=self.ops[i]).op=="addi" and x.args[0]==x.args[1] and x.args[2]]
            changed=set().union(*(writes(self.ops[j]) for j in loop.nodes))
            if self.calls.keys() & loop.nodes: changed.update(CLOBBER)
            parents=[p for p in self.loops if loop.nodes < p.nodes]
            facts.append(dict(invariant_registers=sorted(set(range(1,32))-changed),
                              parent_header=addr(parents[0].head) if parents else None,
                              header=addr(loop.head),latch=addr(loop.latch),
                              exits=[addr(j) for j in sorted(loop.exits)],
                              blocks=[addr(j) for j in sorted(loop.nodes&self.leaders)],
                              candidate_strides=regs))
        return dict(analysis_hints=hints(self),entry=addr(self.entry),blocks=[addr(j) for j in sorted(self.leaders)],
                    calls=[dict(site=addr(i),callee=addr(t) if t is not None else hex(self.external[i]),continuation=addr(i+1))
                           for i,t in self.calls.items()],loops=facts)
