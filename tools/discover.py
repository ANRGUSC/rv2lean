"""Untrusted RV32IM call graph hints for --explore. The producer can decline
an edge. No successful layout or structured execution may cross a declined PC."""
from dataclasses import dataclass
from firmware import address_pair, destinations, jump_destination, require


def signed(w, width):
    return (w & ((1 << (width-1))-1)) - (w & (1 << (width-1)))


@dataclass(frozen=True)
class Address:
    base: int
    indexed: bool = False
    # A pending load from a fixed slot or a word-indexed table.
    load: int | None = None


def pointer(data, base, pc, w):
    """Track local constants, scaled indices and LW results. A stale hint
    at a join is harmless because Lean guards the actual target register."""
    regs = {0: Address(0)}
    for addr in range(max(base, pc-64), pc, 4):
        x = int.from_bytes(data[addr-base:addr-base+4], 'little')
        op, rd, src = x & 127, (x >> 7) & 31, (x >> 15) & 31
        if op in (0x63, 0x67, 0x6f):
            regs = {0: Address(0)}
            continue
        if not rd or op == 0x23:
            continue
        val, other = regs.get(src), regs.get((x >> 20) & 31)
        regs.pop(rd, None)
        if op in (0x17, 0x37):
            regs[rd] = Address(((addr if op == 0x17 else 0) + (x & ~4095)) & 0xffffffff)
        elif x & 0xfff0707f == 0x00201013:  # SLLI by two
            regs[rd] = Address(0, True)
        elif x & 0xfe00707f == 0x33 and val and other:
            if val.load is None and other.load is None and val.indexed != other.indexed:
                regs[rd] = Address((val.base + other.base) & 0xffffffff, True)
        elif val:
            a = (val.base + signed(x >> 20, 12)) & 0xffffffff
            if x & 0x707f == 0x13:
                regs[rd] = Address(a, val.indexed, val.load)
            elif x & 0x707f == 0x2003 and val.load is None:
                regs[rd] = Address(0, val.indexed, a)
    value = regs.get((w >> 15) & 31)
    if value:
        return Address(value.base + signed(w >> 20, 12),value.indexed,value.load)


def table(value, regions, symbols, start, end, link):
    """Suggest destinations from initialized data, never assuming immutable RAM.
    A switch may target blocks within its owner. Calls need function entries."""
    if not value:
        return (), {}
    if value.load is None:
        return ((), {}) if value.indexed else ((value.base & 0xfffffffe,), {})
    cells = {}
    for base, raw in regions:
        if not base <= value.load < base+len(raw):
            continue
        for i in range(256 if value.indexed else 1):
            p = value.load+4*i
            if p+4 > base+len(raw) or (i and p in symbols.data):
                break
            word = int.from_bytes(raw[p-base:p-base+4], 'little')
            dest = (word + value.base) & 0xfffffffe
            if value.indexed and (dest % 4 or not (
                    (not link and start <= dest < end) or dest in symbols.sizes)):
                break
            cells[p] = word
        break
    choices = tuple(sorted({(x+value.base) & 0xfffffffe for x in cells.values()}))
    return choices, cells


def discover(f, entry, length, report, targets, symbols, limit=2048, *, sparse=False):
    require(f["e_flags"] == 0 and entry % 4 == length % 4 == 0, "exploration requires aligned RV32IM")
    segments = [p for p in f.iter_segments() if p["p_type"] == "PT_LOAD"]
    text = next((p for p in segments if p["p_flags"] == 5 and p["p_vaddr"] <= entry
                 and entry+length <= p["p_vaddr"]+p["p_filesz"]), None)
    require(text is not None, "missing executable segment")
    base, data = text["p_vaddr"], text.data()
    regions = [(p["p_vaddr"],p.data()) for p in segments if p["p_flags"] in (4,6)]
    callee = report.get("rescue")=="callee"
    alternate = callee or bool(report.get("millicode"))
    auto_targets = ()
    if callee:
        from deep import callback_candidates,materialized
        refs = materialized(data,base,symbols,entry)
        auto_targets = tuple(dict.fromkeys([*callback_candidates(f,symbols,entry),*refs]))
        report["code_references"] = list(map(hex,refs))
        report["callback_candidates"] = list(map(hex,auto_targets))
    low, high = entry, entry+length
    todo, seen = [(entry, length)], set()
    direct, indirect, slots, blocked, tables = [], {}, {}, {}, {}
    while todo:
        start, n = todo.pop()
        for pc in range(start, start+n, 4):
            if pc in seen:
                continue
            seen.add(pc)
            w = int.from_bytes(data[pc-base:pc-base+4], "little")
            jal, link = w & 127 == 0x6f, (w>>7 & 31)
            cells = {}
            if jal:
                choices = (jump_destination(pc,w),)
            elif w & 0x707f == 0x67 and w != 0x8067:
                choices = targets.get(pc)
                if not choices:
                    dest = address_pair(data,pc-base,pc,w)
                    if dest is None:
                        choices, cells = table(pointer(data,base,pc,w),regions,symbols,start,start+n,link)
                    else:
                        choices = (dest,)
                if not choices and alternate and w==0x28067 and any(
                        (int.from_bytes(data[q-base:q-base+4],"little") & 0xfff)==0x2ef
                        for q in seen):
                    report.setdefault("alternate_returns",[]).append(pc)
                    continue
                if not choices and auto_targets and link in (0,1):
                    choices = auto_targets
                    report.setdefault("callback_sites",[]).append(hex(pc))
                if not choices:
                    blocked[pc] = 'unresolved JALR'
                    continue
            else:
                continue
            if link not in (0,1) and not (alternate and jal and link==5):
                blocked[pc] = 'non-ABI link'
                continue
            # Expand all arms atomically. A bad explicit hint must never
            # silently drop one of the requested destinations.
            lo, hi, pending = low, high, []
            for dest in choices:
                if start <= dest < start+n or dest in seen:
                    continue
                sizes = symbols.sizes.get(dest,set()) - {0}
                if len(sizes) != 1:
                    blocked[pc] = 'missing or ambiguous extent'
                    break
                size, = sizes
                lo, hi = min(lo,dest), max(hi,dest+size)
                if dest%4 or size%4 or lo < base or hi > base+len(data) or hi-lo > limit:
                    blocked[pc] = 'callee outside span budget'
                    break
                pending.append((dest,size))
            if pc in blocked:
                continue
            low, high = lo, hi
            todo.extend(pending)
            if jal:
                direct.extend(dict(pc=hex(pc),target=hex(d),size=k) for d,k in pending)
            else:
                indirect[pc] = choices
                slots.update(cells)
                if len(cells)>1:
                    tables[hex(pc)] = dict(base=hex(min(cells)),entries=len(cells),targets=len(choices))
    destinations(report,targets,indirect)
    if sparse:
        report["discovered_pcs"] = sorted(seen)
    for pc in (() if sparse else range(low,high,4)):
        if pc in seen:
            continue
        w = int.from_bytes(data[pc-base:pc-base+4], "little")
        if w & 127 in (0x67,0x6f) and w != 0x8067:
            blocked[pc] = 'intervening function'
    report.update(direct=direct, tables=tables,
                  pointer_slots={hex(k):hex(v) for k,v in slots.items()},
                  refused={hex(k):v for k,v in blocked.items()})
    return low,high
