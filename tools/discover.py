"""Untrusted RV32IM call graph hints for --explore. The producer can decline
an edge. No successful layout or structured execution may cross a declined PC."""
from elftools.elf.sections import SymbolTableSection
from firmware import address_pair, require


def signed(w, width):
    return (w & ((1 << (width-1))-1)) - (w & (1 << (width-1)))


def pointer(data, base, pc, w, ro):
    """Track local constants and LW results, forgetting facts across transfers.
    A stale hint at a join is harmless: Lean guards the real target register."""
    regs = {0: (0, None)}
    for addr in range(max(base, pc-48), pc, 4):
        x = int.from_bytes(data[addr-base:addr-base+4], 'little')
        op, rd, src = x & 127, (x >> 7) & 31, (x >> 15) & 31
        if op in (0x63, 0x67, 0x6f):
            regs = {0: (0, None)}
            continue
        if not rd or op == 0x23:
            continue
        val = regs.get(src)
        regs.pop(rd, None)
        if op in (0x17, 0x37):
            regs[rd] = (((addr if op == 0x17 else 0) + (x & ~4095)) & 0xffffffff, None)
        elif val is not None:
            a = (val[0] + signed(x >> 20, 12)) & 0xffffffff
            if x & 0x707f == 0x13:
                regs[rd] = a, val[1]
            elif x & 0x707f == 0x2003:
                for start, raw in ro:
                    if start <= a and a+4 <= start+len(raw):
                        word = int.from_bytes(raw[a-start:a-start+4], 'little')
                        regs[rd] = word, (a, word)
    value = regs.get((w >> 15) & 31)
    if value is None:
        return None, None
    return (value[0] + signed(w >> 20, 12)) & 0xfffffffe, value[1]


def discover(f, entry, length, report, targets, limit=2048):
    require(f["e_flags"] == 0 and entry % 4 == length % 4 == 0, "exploration requires aligned RV32IM")
    segments = [p for p in f.iter_segments() if p["p_type"] == "PT_LOAD"]
    text = next((p for p in segments if p["p_flags"] == 5 and p["p_vaddr"] <= entry
                 and entry+length <= p["p_vaddr"]+p["p_filesz"]), None)
    require(text is not None, "missing executable segment")
    base, data = text["p_vaddr"], text.data()
    ro = [(p["p_vaddr"],p.data()) for p in segments if p["p_flags"] == 4]
    low, high = entry, entry+length
    sizes = {}
    for section in f.iter_sections():
        if isinstance(section, SymbolTableSection):
            for s in section.iter_symbols():
                if s["st_info"]["type"] == "STT_FUNC" and s["st_size"] and s["st_shndx"] != "SHN_UNDEF":
                    sizes.setdefault(s["st_value"], set()).add(s["st_size"])
    todo, seen = [(entry, length)], set()
    direct, indirect, slots, blocked = [], {}, {}, {}
    while todo:
        start, n = todo.pop()
        for pc in range(start, start+n, 4):
            if pc in seen:
                continue
            seen.add(pc)
            w = int.from_bytes(data[pc-base:pc-base+4], "little")
            jal = w & 127 == 0x6f
            slot = None
            if jal:
                delta = ((w>>21 & 1023)<<1) + ((w>>20 & 1)<<11) + (w & 0xff000) - ((w>>31)<<20)
                dest = pc + delta
            elif w & 0x707f == 0x67 and w != 0x8067:
                dest = targets.get(pc, address_pair(data,pc-base,pc,w))
                if dest is None:
                    dest, slot = pointer(data,base,pc,w,ro)
                if dest is None:
                    blocked[pc] = 'unresolved JALR'
                    continue
            else:
                continue
            if (w>>7 & 31) not in (0,1):
                blocked[pc] = 'non-ABI link'
                continue
            if not start <= dest < start+n and dest not in seen:
                if len(sizes.get(dest,())) != 1:
                    blocked[pc] = 'missing or ambiguous extent'
                    continue
                size, = sizes[dest]
                lo, hi = min(low,dest), max(high,dest+size)
                if dest%4 or size%4 or lo < base or hi > base+len(data) or hi-lo > limit:
                    blocked[pc] = 'callee outside span budget'
                    continue
                low, high = lo, hi
                todo.append((dest,size))
                if jal:
                    direct.append(dict(pc=hex(pc),target=hex(dest),size=size))
            if not jal:
                indirect[pc] = dest
                if slot:
                    slots[slot[0]] = slot[1]
    require(targets.keys() <= indirect.keys(), "unused or invalid indirect site")
    # Do not pursue calls in unrelated functions interleaved by the linker.
    # Every byte of the contiguous image still has to decode and validate.
    for pc in range(low,high,4):
        if pc in seen:
            continue
        w = int.from_bytes(data[pc-base:pc-base+4], "little")
        if w & 127 in (0x67,0x6f) and w != 0x8067:
            blocked[pc] = 'intervening function'
    report.update(direct=direct,indirect={hex(k):hex(v) for k,v in indirect.items()},
                  pointer_slots={hex(k):hex(v) for k,v in slots.items()},
                  refused={hex(k):v for k,v in blocked.items()})
    return low,high
