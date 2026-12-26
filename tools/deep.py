"""Late-stage trace hints. Neither the trace nor the proposed ranks are trusted."""
from collections import defaultdict
from analysis import LOADS
from probe import search, SIZE, MASK


def infer(samples,edges=None,*,prefer=(),skip=()):
    """Search monotone registers, unsigned gaps and finite phase orders.
    Registers in `skip` hold a value the checker does not know at the header."""
    if len(samples)<2 or edges==[]:
        # A zero rank allows a first exit but forbids even one back edge.
        return "v.get 0"
    def decreases(xs):
        if edges is not None:
            return all(xs[i-1]>xs[i] for i in edges)
        return all(a>b for a,b in zip(xs,xs[1:]))
    columns = {i:[s[i] for s in samples] for i in range(1,32) if i not in skip}
    # At a nested latch, a temporary that only increases on this trace
    # can be unknown at entry. Prefer a decreasing branch operand and then
    # a decreasing ABI register. Lean still checks every actual back edge.
    for i in prefer:
        if i in columns and decreases(columns[i]):
            return f"v.get {i}"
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
    # Last resort for countdowns with resets: the outer counter need
    # only progress on edges where the inner counter may restart.
    return lexicographic(columns, edges if edges is not None else range(1,len(samples)), prefer)


def lexicographic(columns, edges, prefer=()):
    """Pack two unsigned words in a Nat. Lean validates the actual back edges.

    Differences are old minus new, so a positive value means progress.
    Rank the minor component only on the edges where the major ties.
    Reversing an increasing component uses the same unsigned complement
    as the one-register search. Do not mask the packed rank to RV32.
    """
    order = dict.fromkeys([i for i in prefer if i in columns] + list(columns))
    deltas = {i: tuple(columns[i][k-1] - columns[i][k] for k in edges) for i in order}
    def term(i, sign):
        return f"v.get {i}" if sign == 1 else f"({MASK} - v.get {i})"
    for i, ds in deltas.items():
        if not any(ds) or (min(ds) < 0 < max(ds)):
            continue
        ties = [k for k, d in enumerate(ds) if not d]
        if not ties:
            continue  # already handled by the scalar search
        major = term(i, 1 if max(ds) > 0 else -1)
        for j, minor in deltas.items():
            if i == j:
                continue
            for sign in (1, -1):
                if all(sign * minor[k] > 0 for k in ties):
                    return f"4294967296 * {major} + {term(j, sign)}"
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
    if report["rescue"]=="latch" or report.get("cyclic_patch"):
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


def materialized(text,base,symbols,entry):
    """Adjacent LUI/AUIPC + ADDI pairs materializing a code pointer, e.g.
    a private callback passed through several helpers in a register."""
    from struct import iter_unpack
    from discover import signed
    prev = 0
    refs = set()
    for i,(w,) in enumerate(iter_unpack("<I",text[:len(text)//4*4])):
        rd = prev>>7&31
        if prev&127 in (0x37,0x17) and rd and w&0x707f==0x13 and w>>15&31==rd and w>>7&31:
            pc = base+(i-1)*4 if prev&127==0x17 else 0
            dst = (pc+(prev&0xfffff000)+signed(w>>20,12))&MASK
            ns = symbols.sizes.get(dst,())
            if dst!=entry and not dst%4 and len(ns)==1 and 0<min(ns)<=4096 and not min(ns)%4:
                refs.add(dst)
        prev = w
    return sorted(refs,key=lambda addr:(min(symbols.sizes[addr]),addr))[:16]



def layouts(g,patches):
    """Break cyclic pointer fills at offsets actually loaded by the program."""
    offsets = {op.args[2] for op in g.ops if op and op.op=="lw" and -16<=op.args[2]<=64}
    args = (4096,8192,1,1,1,1,1,1)
    for fill in (16,64,256):
        for offset in sorted(offsets,key=lambda x:abs(x-4)):
            for value in (0,fill|1):
                patch = {fill+offset+i:b for i,b in enumerate(value.to_bytes(4,"little"))}
                if not patches.keys() & patch.keys():
                    yield args,fill,{**patches,**patch}
