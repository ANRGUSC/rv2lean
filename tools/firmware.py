"""Selection is an untrusted hint. Emit the selected bytes and all data segments."""
from elftools.elf.elffile import ELFFile
from elftools.elf.sections import SymbolTableSection
from hashlib import sha256
import io


def require(test, msg):
    if not test: raise ValueError(msg)


def numbers(f, symbol, address, size):
    matches=set()
    for section in f.iter_sections():
        if not isinstance(section, SymbolTableSection): continue
        for sym in section.iter_symbols():
            if sym["st_info"]["type"]!="STT_FUNC" or sym["st_shndx"]=="SHN_UNDEF":
                continue
            if (sym.name==symbol if symbol else sym["st_value"]==address):
                matches.add((sym["st_value"],sym["st_size"]))
    if symbol or size is None:
        require(len(matches)==1,"need a unique, sized function or --address with --size")
        address,length=matches.pop()
        require(size is None or not length or size==length, "size disagrees with symbol")
        size=size if size is not None else length
    require(address and size>0, "empty selection or missing function extent")
    return address,size


def select(raw, args, report):
    app = getattr(args, "idf_app", None)
    if app:
        from idf import region, inspect
        require(args.esp32_c3, "--idf-app requires --esp32-c3")
    f=ELFFile(io.BytesIO(raw))
    require(f.elfclass==32 and f.little_endian and f["e_type"]=="ET_EXEC" and
            f["e_machine"]=="EM_RISCV" and f["e_flags"] in (0,1), "expected static RV32IM[C] ILP32")
    for section in f.iter_sections():
        require(section["sh_type"] not in {"SHT_REL","SHT_RELA","SHT_RELR"} or
                (not section["sh_flags"] & 2 and section["sh_info"] and
                 not f.get_section(section["sh_info"])["sh_flags"] & 2), "allocated relocations unsupported")
    step=2 if f["e_flags"] else 4
    entry,length=numbers(f,args.symbol,args.address,args.size)
    spans=[(entry,length)] + [numbers(f,n,None,None) for n in args.include]
    low=min(a for a,_ in spans)
    high=max(a+n for a,n in spans)
    if getattr(args, "auto", False):
        require(not args.include, "use either --auto or --include")
        targets = {}
        for spec in getattr(args, "target", []):
            site, sep, symbol = spec.partition("=")
            require(sep and symbol, "expected --target PC=SYMBOL")
            pc = int(site, 0)
            require(pc not in targets, "duplicate indirect site")
            targets[pc] = numbers(f,symbol,None,None)[0]
        if getattr(args, "explore", False):
            from discover import discover
            low,high = discover(f,entry,length,report,targets)
        else:
            low,high = direct_span(f,entry,length,report,targets=targets)
    require(all(a%step==0 and n%step==0 for a,n in spans),"misaligned function boundary")
    regions, seen, text = [], [], None
    report["segments"]=[]
    for seg in f.iter_segments():
        if seg["p_type"]!="PT_LOAD":
            require(seg["p_type"] not in ("PT_DYNAMIC","PT_INTERP","PT_TLS"),"dynamic loading or TLS unsupported")
            continue
        a,n,k,off,flags,align=[seg[h] for h in ("p_vaddr","p_memsz","p_filesz","p_offset","p_flags","p_align")]
        require(k<=n and off+k<=len(raw) and a+n<=2**32,"truncated, oversized or wrapping segment")
        if not n: continue
        if app:
            kind = region(a,n)
            require(kind and flags in {"dram":(4,6), "drom":(4,6), "iram":(5,7),
                                      "irom":(5,), "rtc":(4,6)}[kind],
                    "unexpected IDF segment permissions or address")
        else:
            require(flags in (4,5,6),"expected R, RW or RX segment")
        require(align in (0,1) or (align&(align-1)==0 and (a-off)%align==0),"invalid segment alignment")
        require(all(a+n<=x or y<=a for x,y in seen),"overlapping virtual segments")
        seen.append((a,a+n))
        data=raw[off:off+k]
        report["segments"].append(dict(vaddr=hex(a),paddr=hex(seg["p_paddr"]),flags=flags,
                                        filesz=k,memsz=n,offset=off,sha256=sha256(data).hexdigest()))
        if flags in (5,7):
            if a<=low and high<=a+k:
                pos=off+low-a
                text=(low,entry,pos,raw[pos:pos+high-low])
            continue
        if args.esp32_c3 and not app:
            permitted=[(0x3fc80000,0x3fce0000),(0x50000000,0x50002000)]
            if flags==4: permitted.append((0x3c000000,0x3c800000))
            require(any(x<=a and a+n<=y for x,y in permitted),"data outside ESP32-C3 DROM/DRAM/RTC")
        regions.append((a,n,flags==6,data))
    require(text is not None,"selection must be contained in one file-backed RX segment")
    if app:
        regions = inspect(app.read_bytes(), raw, f["e_entry"], text, report)
    report["selection"]=dict(start=hex(low),end=hex(high),entry=hex(entry),offset=text[2])
    desc=[f'  ⟨⟨{hex(a)}, {n}, {str(w).lower()}⟩, "{data.hex()}"⟩' for a,n,w,data in regions]
    label = ("Initialized data from the IDF app. BSS, noinit and code aliases are excluded."
             if app else "Non-executable PT_LOAD contents, using virtual addresses.")
    return text,(f"/-- {label} -/\n"
                 "def dataImage : List DataSegment := [\n"+",\n".join(desc)+" ]\n\n"
                 "def initialized (s : State) := Mapped dataImage s\n\n")


def address_pair(data, offset, pc, w):
    """Suggest a JALR target from a preceding AUIPC/LUI and optional ADDI.
    This pattern never justifies the edge. The generated guard checks rs1."""
    src = (w >> 15) & 31
    if not src or offset < 4:
        return None
    delta = (w >> 20) - ((w >> 31) << 12)
    prev = int.from_bytes(data[offset-4:offset],"little")
    pc -= 4
    if prev & 0x707f == 0x13 and (prev >> 7) & 31 == src and offset >= 8:
        delta += (prev >> 20) - ((prev >> 31) << 12)
        src = (prev >> 15) & 31
        prev = int.from_bytes(data[offset-8:offset-4],"little")
        pc -= 4
    if not src or (prev >> 7) & 31 != src or prev & 127 not in (0x17,0x37):
        return None
    return ((pc if prev & 127 == 0x17 else 0) + (prev & ~4095) + delta) & 0xfffffffe


def direct_span(f, entry, length, report, limit=768, *, targets=None):
    """Find a contiguous RV32IM span closed under JAL and proposed JALR edges.

    Symbols and this cheap J-immediate scan are only hints. The normal selector
    checks the final file/segment range and Lean verifies every selected word.
    """
    require(f["e_flags"] == 0, "automatic call discovery requires RV32IM")
    require(entry % 4 == length % 4 == 0 and length > 0, "invalid initial function range")
    end = entry + length
    seg = next((p for p in f.iter_segments() if p["p_type"] == "PT_LOAD"
                and p["p_flags"] == 5 and p["p_vaddr"] <= entry
                and end <= p["p_vaddr"] + p["p_filesz"]), None)
    require(seg is not None, "entry must fit one executable segment")
    data, base = seg.data(), seg["p_vaddr"]
    low, high = entry, end
    hints, sizes = [], None
    targets, indirect = targets or {}, {}
    # An explicitly sized entry may already be wider. Only cap expansion.
    while True:
        previous = (low, high)
        for pc in range(low, high, 4):
            w = int.from_bytes(data[pc-base:pc-base+4], "little")
            if w & 127 == 0x6f:
                delta = ((w >> 21 & 1023) << 1) + ((w >> 20 & 1) << 11) + (w & 0xff000) - ((w >> 31) << 20)
                target = pc + delta
            elif w & 0x707f == 0x67 and w != 0x8067 and (w >> 7) & 31 in (0,1):
                target = targets.get(pc)
                if target is None:
                    target = address_pair(data,pc-base,pc,w)
                require(target is not None, f"unsupported indirect transfer at {pc:#x}")
                indirect[pc] = target
            else:
                continue
            if low <= target < high:
                continue
            if sizes is None:
                sizes = {}
                for section in f.iter_sections():
                    if isinstance(section, SymbolTableSection):
                        for sym in section.iter_symbols():
                            if (sym["st_info"]["type"] == "STT_FUNC" and sym["st_size"]
                                    and sym["st_shndx"] != "SHN_UNDEF"):
                                sizes.setdefault(sym["st_value"],set()).add(sym["st_size"])
            require(len(sizes.get(target,())) == 1, f"missing or ambiguous callee at {target:#x}")
            size, = sizes[target]
            require(target % 4 == size % 4 == 0 and base <= target
                    and target+size <= base+len(data), "callee outside executable segment")
            low, high = min(low,target), max(high,target+size)
            require(high-low <= limit, f"direct call span exceeds {limit} bytes")
            hints.append(dict(pc=hex(pc), target=hex(target), size=size))
        if previous == (low,high):
            require(targets.keys() <= indirect.keys(), "unused or invalid indirect site")
            report["indirect"] = {hex(k):hex(v) for k,v in indirect.items()}
            report["direct"] = [item for item in hints if int(item["pc"],0) not in indirect]
            return low,high
