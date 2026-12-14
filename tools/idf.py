"""Read a plain, SHA-appended ESP32-C3 application image (not a flash dump).

The IDF linker emits virtual padding, codeless dummy sections and aliases.
Use the boot image to identify initialized bytes instead of assuming that the
linker's PT_LOAD table describes a contiguous RAM dump. All parsing is untrusted.
"""
from functools import reduce
from hashlib import sha256
from operator import xor
from struct import unpack_from


def require(ok, why):
    if not ok:
        raise ValueError("ESP-IDF: " + why)


def region(p, n):
    for name, lo, hi in (("drom", 0x3c000000, 0x3c800000),
                         ("dram", 0x3fc80000, 0x3fce0000),
                         ("iram", 0x40380000, 0x403e0000),
                         ("irom", 0x42000000, 0x42800000),
                         ("rtc", 0x50000000, 0x50002000)):
        if lo <= p and p+n <= hi:
            return name
    return None


def inspect(app, raw, entry, selected, report):
    require(len(app) >= 208+33 and app[0] == 0xe9 and app[12:14] == b'\x05\x00',
            "expected an ESP32-C3 application")
    require(app[23] == 1 and sha256(app[:-32]).digest() == app[-32:], "invalid image digest")
    require(app[32:36] == bytes.fromhex("3254cdab") and app[176:208] == sha256(raw).digest(),
            "application descriptor does not bind this ELF")
    require(unpack_from("<I", app, 4)[0] == entry, "ELF entry differs from boot entry")
    require(1 <= app[1] <= 16, "invalid segment count")
    pos, checksum = 24, 0xef
    initialized, segments, occupied = [], [], []
    start, _, _, text = selected
    match = None
    boot = False
    for i in range(app[1]):
        require(pos+8 <= len(app)-33, "truncated segment header")
        address, length = unpack_from("<II", app, pos)
        pos += 8
        require(length % 4 == 0 and pos+length <= len(app)-33, "bad segment extent")
        data = app[pos:pos+length]
        checksum = reduce(xor, data, checksum)
        kind = region(address, length)
        if address == 0:
            require(not any(data), "nonzero padding")
            pos += length
            continue
        require(kind and length, "unknown or empty segment")
        if kind in ("drom", "irom"):
            require(address % 65536 == pos % 65536, "flash mapping does not match file offset")
        phys = address - 0x700000 if kind == "iram" else address
        require(all(phys+length <= a or b <= phys for a,b in occupied), "overlapping RAM or flash aliases")
        occupied.append((phys,phys+length))
        segments.append(dict(address=hex(address), size=length, kind=kind, offset=pos,
                             sha256=sha256(data).hexdigest()))
        if kind in ("iram","irom"):
            boot |= address <= entry < address+length
            if address <= start and start+len(text) <= address+length:
                off = start-address
                require(data[off:off+len(text)] == text, "selected code differs in application")
                match = pos+off
        else:
            initialized.append((address, length, kind != "drom", data))
        pos += length
    require(pos // 16 * 16 + 16 == len(app)-32 and not any(app[pos:-33]),
            "incorrect image padding or trailing bytes")
    require(checksum == app[-33], "invalid segment checksum")
    require(boot and match is not None, "missing boot entry or selected code")
    report["idf"] = dict(sha256=sha256(app).hexdigest(), entry=hex(entry), segments=segments,
                         selected_offset=match, selected_sha256=sha256(text).hexdigest())
    return initialized
