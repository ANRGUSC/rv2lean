"""Selection is an untrusted hint. Emit the selected bytes and all data segments."""
from elftools.elf.elffile import ELFFile
from elftools.elf.sections import SymbolTableSection
from hashlib import sha256
from collections import defaultdict
import io
from struct import Struct


def require(test, msg):
    if not test: raise ValueError(msg)


class Symbols:
    """One pass for selection, callback hints, extents and data boundaries."""
    def __init__(self, elf):
        self.names = defaultdict(set)
        self.sizes = defaultdict(set)
        self.data = set()
        for section in elf.iter_sections():
            if not isinstance(section, SymbolTableSection):
                continue
            # As in the corpus linker, scan fixed-width ELF32 records. Avoid
            # constructing a full Python Symbol for each local assembler label.
            record = Struct("<IIIBBH")
            raw = section.data()
            require(elf.elfclass == 32 and elf.little_endian and
                    section["sh_entsize"] == record.size and len(raw)%record.size == 0,
                    "invalid ELF32 symbol table")
            strings = section.stringtable.data()
            for offset,pc,size,info,_,index in record.iter_unpack(raw):
                if index == 0:  # SHN_UNDEF
                    continue
                if info & 15 == 2:  # STT_FUNC
                    end = strings.find(b"\0",offset)
                    require(end >= 0, "missing function name")
                    name = strings[offset:end].decode("utf-8",errors="replace")
                    self.names[name].add((pc,size))
                    self.sizes[pc].add(size)
                else:
                    self.data.add(pc)
                    if size:
                        self.data.add(pc+size)

    def select(self, symbol, address=None, size=None):
        matches = self.names.get(symbol,()) if symbol else {
            (address,n) for n in self.sizes.get(address,())}
        if symbol or size is None:
            require(len(matches)==1,"need a unique, sized function or --address with --size")
            (address,length), = matches
            require(size is None or not length or size==length, "size disagrees with symbol")
            size=size if size is not None else length
        require(address and size>0, "empty selection or missing function extent")
        return address,size


def jump_destination(pc, word):
    delta = ((word>>21 & 1023)<<1) + ((word>>20 & 1)<<11) + (word & 0xff000) - ((word>>31)<<20)
    return pc + delta


def destinations(report, targets, indirect):
    require(targets.keys() <= indirect.keys(), "unused or invalid indirect site")
    report["indirect"] = {hex(k):hex(v[0]) if len(v)==1 else list(map(hex,v))
                          for k,v in indirect.items()}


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
    symbols = Symbols(f)
    entry,length=symbols.select(args.symbol,args.address,args.size)
    spans=[(entry,length)] + [symbols.select(n) for n in args.include]
    low=min(a for a,_ in spans)
    high=max(a+n for a,n in spans)
    if getattr(args, "auto", False):
        require(not args.include, "use either --auto or --include")
        targets = {}
        for spec in getattr(args, "target", []):
            site, sep, symbol = spec.partition("=")
            require(sep and symbol, "expected --target PC=SYMBOL")
            pc = int(site, 0)
            dest = symbols.select(symbol)[0]
            choices = targets.setdefault(pc,set())
            require(dest not in choices, "duplicate indirect destination")
            choices.add(dest)
        targets = {pc:tuple(sorted(ds)) for pc,ds in targets.items()}
        # Destinations seen in sampled runs. Each still gets a checked guard.
        targets = {**getattr(args,"observed",{}),**targets}
        if getattr(args, "explore", False):
            from discover import discover
            sparse = getattr(args, "sparse", False)
            low,high = discover(f,entry,length,report,targets,symbols,
                                limit=2**32 if sparse else 2048, sparse=sparse)
        else:
            low,high = direct_span(f,entry,length,report,targets,symbols)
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


def direct_span(f, entry, length, report, targets, symbols, limit=768):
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
    hints, indirect = [], {}
    # Only visit new bytes when the contiguous span grows in either direction.
    pending = [(low, high)]
    while pending:
        start, stop = pending.pop()
        for pc in range(start, stop, 4):
            w = int.from_bytes(data[pc-base:pc-base+4], "little")
            if w & 127 == 0x6f:
                choices = (jump_destination(pc,w),)
            elif w & 0x707f == 0x67 and w != 0x8067 and (w >> 7) & 31 in (0,1):
                choices = targets.get(pc)
                if not choices:
                    target = address_pair(data,pc-base,pc,w)
                    require(target is not None, f"unsupported indirect transfer at {pc:#x}")
                    choices = (target,)
                indirect[pc] = choices
            else:
                continue
            for target in choices:
                if low <= target < high:
                    continue
                sizes = symbols.sizes.get(target,set()) - {0}
                require(len(sizes) == 1, f"missing or ambiguous callee at {target:#x}")
                size, = sizes
                require(target % 4 == size % 4 == 0 and base <= target
                        and target+size <= base+len(data), "callee outside executable segment")
                lo, hi = min(low,target), max(high,target+size)
                require(hi-lo <= limit, f"direct call span exceeds {limit} bytes")
                if lo < low:
                    pending.append((lo,low))
                if hi > high:
                    pending.append((high,hi))
                low, high = lo, hi
                if pc not in indirect:
                    hints.append(dict(pc=hex(pc), target=hex(target), size=size))
    destinations(report,targets,indirect)
    report["direct"] = hints
    return low, high
