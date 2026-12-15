"""Untrusted hints for the final search tier. Invert bounded bit-field operations."""
from collections import deque

MASK = (1 << 32)-1


def extend(trace, op, x, y):
    """Follow one input only. Replay will detect infeasible guesses and aliasing."""
    if trace and len(trace)<13 and op in ("slli","srli","andi","and","ori","or","xori","xor","addi","add","sub"):
        return trace+((op,x,y),)
    return None


def change(trace, value, args, fill, memory):
    source, index, width = trace[0]
    for op,x,y in reversed(trace[1:]):
        value &= MASK
        if op=="slli":
            value >>= y & 31
        elif op=="srli":
            value <<= y & 31
        elif op in ("andi","and"):
            value = (value & y) | (x & ~y)
        elif op in ("ori","or"):
            value = (value & ~y) | (x & y)
        elif op in ("xori","xor"):
            value ^= y
        elif op=="sub":
            value += y
        else:
            value -= y
    value &= (1 << (8*width))-1
    if source=="reg":
        if value and value!=args[index]:
            return args[:index]+(value,)+args[index+1:],fill,memory
    else:
        patch = {index+i:b for i,b in enumerate(value.to_bytes(width,"little"))}
        if any(memory.get(i,(fill>>(8*(i%4))) & 255)!=b for i,b in patch.items()):
            return args,fill,{**memory,**patch}
    return None


class Branches:
    """Bound the number of seeds derived from any one comparison."""
    def __init__(self):
        self.queue = deque()
        self.seen = set()
        self.counts = {}

    def branch(self,pc,taken,left,right,x,y,args,fill,patches):
        self.seen.add((pc,taken))
        goal = (pc,not taken)
        if goal in self.seen or self.counts.get(goal,0)>=8:
            return
        for source,bound in ((left,y),(right,x)):
            if not source:
                continue
            for value in (bound,bound+1,0x80000000,bound-1):
                seed = change(source,value,args,fill,patches)
                if seed:
                    self.queue.append((goal,seed))
                    self.counts[goal] = self.counts.get(goal,0)+1

    def candidates(self):
        while self.queue:
            goal, seed = self.queue.popleft()
            if goal not in self.seen:
                yield seed
