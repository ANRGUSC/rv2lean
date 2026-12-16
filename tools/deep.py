"""Late-stage trace hints. Neither the trace nor the proposed ranks are trusted."""
from collections import defaultdict
from analysis import LOADS
from probe import search, SIZE, MASK


def infer(samples,edges=None):
    """Search monotone registers, unsigned gaps and finite phase orders."""
    if len(samples)<2 or edges==[]:
        # A zero rank allows a first exit but forbids even one back edge.
        return "v.get 0"
    def decreases(xs):
        if edges is not None:
            return all(xs[i-1]>xs[i] for i in edges)
        return all(a>b for a,b in zip(xs,xs[1:]))
    columns = {i:[s[i] for s in samples] for i in range(1,32)}
    for i,x in columns.items():
        if decreases(x):
            return f"v.get {i}"
        if decreases([MASK-v for v in x]):
            return f"4294967295 - v.get {i}"
    for i,x in columns.items():
        if len(set(x))<2:
            continue
        for j,y in columns.items():
            if decreases([(a-b)&MASK for a,b in zip(x,y)]):
                return f"mask (modulus + v.get {i} - v.get {j})"
    if edges is None and len(samples)<=16:
        for i,x in columns.items():
            if len(set(x))==len(x):
                rank = "0"
                for k,v in enumerate(reversed(x[:-1]),1):
                    rank = f"(if v.get {i} = {v} then {k} else {rank})"
                return rank
    return None


def enrich(g,plans,report):
    """Expose individual input bytes when a later narrow write overlaps a load."""
    first, incoming = defaultdict(list), defaultdict(list)
    last = None
    for index,plan in enumerate(plans[:8]):
        addresses = set()
        def visit(pc,op,reg,mem):
            nonlocal last
            if not index and len(first[pc])<128:
                first[pc].append(tuple(reg))
                incoming[pc].append(last)
            last = pc
            if op.op in LOADS:
                _,base,off = op.args
                p = (reg[base]+off)&MASK
                for j in range(p,p+LOADS[op.op]):
                    if j not in mem:
                        addresses.add(j)
        ok = search(g,tuple(plan["args"]),plan["fill"],dict(plan["patches"]),plan["steps"],
                    sp=plan.get("sp",SIZE),field_limit=512,visit=visit)
        if ok and len(addresses)<=512:
            plan["fields"] = sorted(set(plan["fields"]) | {hex(j) for j in addresses})
    report["_samples"] = first
    if report["rescue"]=="latch":
        report["_incoming"] = incoming


def callback_candidates(elf, symbols, entry):
    """Only use symbol-sized function starts found in allocated data, never ELF headers."""
    refs = set()
    for section in elf.iter_sections():
        if section["sh_type"]!="SHT_PROGBITS" or section["sh_flags"]&6 != 2:
            continue
        raw = section.data()
        for i in range(-section["sh_addr"]%4,len(raw)-3,4):
            addr = int.from_bytes(raw[i:i+4],"little")
            if addr!=entry and addr%4==0 and addr in symbols.sizes and len(symbols.sizes[addr])==1:
                n = next(iter(symbols.sizes[addr]))
                if 0<n<=1024 and n%4==0:
                    refs.add(addr)
    return tuple(sorted(refs,key=lambda a:(min(symbols.sizes[a]),a))[:8])
