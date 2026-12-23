"""Bind C3 dynamic RAM witnesses to the ELF linker maps."""
from io import BytesIO

from elftools.elf.elffile import ELFFile

from idf import inspect, region, require


def heap_start(raw: bytes) -> int:
    elf = ELFFile(BytesIO(raw))
    symbols = elf.get_section_by_name(".symtab")
    require(symbols is not None, "missing linker symbols")
    starts = symbols.get_symbol_by_name("_heap_start") or []
    require(len(starts) == 1 and starts[0]["st_shndx"] == "SHN_ABS", "ambiguous _heap_start")
    start = starts[0]["st_value"]
    require(region(start, 1) == "dram", "_heap_start outside C3 DRAM")
    # A zero-length padding section is possible. Its end must agree with the symbol.
    markers = []
    for section in elf.iter_sections():
        lo, size = section["sh_addr"], section["sh_size"]
        if section.name == ".dram0.heap_start":
            markers.append(lo + size)
        if section["sh_flags"] & 2 and size and lo < 0x3fce0000 and lo + size > 0x3fc80000:
            require(region(lo, size) == "dram" and lo + size <= start,
                    f"{section.name} extends into dynamic memory or outside C3 DRAM")
    require(markers == [start], "heap marker differs from _heap_start")
    return start


def render(starts: dict[str, int]) -> bytes:
    require(starts.keys() == {"gateway", "tasmota", "emonwifi"}, "expected three heap starts")
    rows = ["-- Generated from the three development ELF files by tools/firmware_layout.py.",
            "namespace FirmwareHeap", ""]
    rows.extend(f"def {app} : Nat := {starts[app]:#x}" for app in sorted(starts))
    return "\n".join([*rows, "", "end FirmwareHeap", ""]).encode()


def check(starts: dict[str, int], source: bytes) -> None:
    require(render(starts) == source, "Lean heap limits differ from the original ELF files")


# Addresses refer to the unmodified linked objects. Dynamic buffers and
# other per-run allocations are handled separately by FixturePlacement.
OBJECTS = {
    "gateway": {
        "_Z9jsonQueueB5cxx11": (0x3fc9b638, 40),
        "queueLength": (0x3fc94d0c, 4),
        "maxQueueLength": (0x3fca1c74, 4),
        "receivedMessages": (0x3fca1c78, 4),
        "blockedMessages": (0x3fca1c7c, 4),
        "queueLengthSum": (0x3fca1c80, 4),
        "_ZL20previousGatewayState": (0x3fca1c84, 4),
        "gatewayState": (0x3fca1c88, 4),
        "xQueueMutex": (0x3fca1c64, 4),
        "__stack_chk_guard": (0x3fca1d28, 4),
        "SYSConfig": (0x3fc9acc8, 12),
    },
    "tasmota": {
        "settings_crc32": (0x3fc9ba1c, 4),
        "_ZZ12DigitalWritejjjE12pinmode_init": (0x3fc9b9c8, 8),
        "LittleFS": (0x3fc8fbf4, 12),
        "XdrvMailbox": (0x3fc8fa34, 28),
        "Settings": (0x3fc9ba48, 4),
        "ffs_type": (0x3fc9ba18, 1),
        "ffsp": (0x3fc9ba2c, 4),
        "TasmotaGlobal": (0x3fc905cc, 7696),
    },
}


def linked_storage(name: str, raw: bytes, app: bytes, entry: int) -> dict:
    """Object locations are separate from their values after initialization."""
    elf = ELFFile(BytesIO(raw))
    table = elf.get_section_by_name(".symtab")
    require(table is not None, "missing symbol table")
    result = {}
    for symbol, (addr, size) in OBJECTS[name].items():
        matches = table.get_symbol_by_name(symbol) or []
        require(len(matches) == 1, f"missing or ambiguous symbol {symbol}")
        obj = matches[0]
        index = obj["st_shndx"]
        require(obj["st_info"]["type"] == "STT_OBJECT" and obj["st_value"] == addr
                and obj["st_size"] == size and isinstance(index, int) and 0 < index < elf.num_sections(),
                f"unexpected object layout for {symbol}")
        section = elf.get_section(index)
        base = section["sh_addr"]
        require(section["sh_flags"] & 7 == 3 and base <= addr <= base + section["sh_size"] - size,
                f"unmapped object {symbol}")
        result[symbol] = {"address": hex(addr), "size": size, "section": section.name}
        if symbol == "queueLength":
            require(section["sh_type"] == "SHT_PROGBITS", "queueLength is not initialized data")
            value = section.data()[addr-base:addr-base+4]
            require(value == bytes.fromhex("ffffffff"), "unexpected ELF queueLength initializer")
            boot = next(s for s in elf.iter_sections() if s["sh_flags"] & 6 == 6 and
                        s["sh_addr"] <= entry < s["sh_addr"] + s["sh_size"])
            offset = entry - boot["sh_addr"]
            regions = inspect(app, raw, entry, (entry, None, None, boot.data()[offset:offset+2]), {})
            loaded = [data[addr-lo:addr-lo+4] for lo, n, writable, data in regions
                      if writable and lo <= addr <= lo + n - 4]
            require(loaded == [value], "unexpected app queueLength initializer")
            result[symbol]["initialized_bytes"] = value.hex()
    return result
