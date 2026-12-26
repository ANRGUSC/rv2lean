"""Bind Tasmota's linked persistence wrappers to the original TS-D ELF and app.

Two tables are generated. TasmotaPersistImage.lean holds the command, save and
boot wrappers. TasmotaHeapImage.lean holds the code that TfsSaveFile runs to
open `/.settings`, down to the allocator, and the constants that code reads.
"""
from __future__ import annotations

import argparse
from io import BytesIO
import json
from pathlib import Path

from elftools.common.exceptions import ELFError
from elftools.elf.elffile import ELFFile

from firmware import Symbols, require
from firmware_preflight import digest, preflight
from firmware_tasmota import APP_SHA256, ELF_SHA256, IMAGE, packets
from idf import inspect

TABLE = IMAGE.with_name("TasmotaPersistImage.lean")
HEAP_TABLE = IMAGE.with_name("TasmotaHeapImage.lean")
WINDOWS = {
    "__riscv_save_12": [(0x40387760, 0x40387792)],
    "__riscv_save_0": [(0x40387794, 0x403877a0)],
    "__riscv_restore_12": [(0x403877a0, 0x403877c8)],
    "_Z16CmndPowerOnStatev": [(0x4201008a, 0x420100f2)],
    "_Z11TfsSaveFilePKcPKhj": [(0x4203d5ce, 0x4203d648)],
    "_Z7NvmSavePKcS0_PKvj": [(0x4200c2a2, 0x4200c2f0)],
    "_Z11TfsLoadFilePKcPhj": [(0x4203dd48, 0x4203ddd4)],
    "_Z7NvmLoadPKcS0_Pvj": [(0x4200c252, 0x4200c2a2)],
    "_Z12SettingsSaveh": [(0x42002bb2, 0x42002d2c)],
    "_Z5setupv": [(0x42004d6a, 0x42004dd0), (0x42004e08, 0x42004e7c), (0x42004ebe, 0x42004eca),
                  (0x42004f66, 0x42004fce), (0x42006782, 0x4200679a)],
    "_Z16GetSettingsCrc32v": [(0x420005cc, 0x420005da)],
    "_ZN2fs10LittleFSFS5beginEbPKchS2_.constprop.0": [(0x4208db8a, 0x4208dbe2), (0x4208dbec, 0x4208dc02)],
    "esp_littlefs_mounted": [(0x4210982a, 0x42109862)],
    "esp_littlefs_by_label": [(0x42108916, 0x42108986)],
    "esp_vfs_littlefs_register": [(0x42109b04, 0x42109b1a), (0x42109b62, 0x42109b6e)],
    "esp_littlefs_init": [(0x4210990e, 0x421099f2), (0x42109a8c,0x42109aa6), (0x42109b00,0x42109b04)],
    "esp_littlefs_free": [(0x421089b4, 0x421089c0), (0x421089fc, 0x42108a04)],
}
BOUNDARIES = {
    "_Z18ResponseCmndNumberi": 0x420033be, "_Z19ExecuteCommandPowerjjj": 0x4200fcfa,
    "_Z12XsnsXdrvCallj": 0x4200df8e, "strlcpy": 0x400003f0,
    "_Z12SettingsTextj": 0x4200068a,
    "free": 0x4038aaaa, "strdup": 0x4214d208, "calloc": 0x4038aaae,
    "esp_partition_find_first": 0x420c52c8, "_Z7UfsInfojj": 0x42039e2e,
    "vPortEnterCritical": 0x40386ef4, "vPortExitCritical": 0x40386f20,
    "xQueueCreateMutex": 0x4215f4b0, "xQueueSemaphoreTake": 0x4215fa32,
    "xQueueGenericSend": 0x4215f678,
    "_ZN2fs2FS4openEPKcS2_b": 0x4208a02a, "_ZNK2fs4FilecvbEv": 0x4208797c,
    "_ZN2fs4File5writeEPKhj": 0x420879d4, "_ZN2fs4File5closeEv": 0x42089d0e,
    "_ZNSt14__shared_countILN9__gnu_cxx12_Lock_policyE1EED2Ev.lto_priv.0": 0x4207a808,
    "_ZN2fs4File4readEPhj": 0x42087a60, "_ZNK2fs4File4sizeEv": 0x42087b32,
    "nvs_open": 0x420ceff6, "nvs_set_blob": 0x420cf218, "nvs_commit": 0x420cf1d8,
    "nvs_close": 0x420cf432, "nvs_get_blob": 0x420cf394,
    "_Z6AddLogjPKcz": 0x42002040, "_Z11GetCfgCrc32Phj": 0x42000596,
    "_Z23CounterInterruptDisableb": 0x42068390, "_Z15RtcSettingsSavev": 0x42000428,
}
DATA = {0x3c1e7e98: b"spiffs\0", 0x3c1e7ea0: b"fs_1\0", 0x3c1e7ea8: b"ffat\0",
        0x3c2061a4: b"w\0", 0x3c1e643c: b"r\0", 0x3c1e77ac: b"/.settings\0",
        0x3c1e5ab4: b"main\0", 0x3c1e79d0: b"Settings\0"}

# The settings-file open, from TfsSaveFile through the FS and VFS layers to the
# LittleFS driver, and the way back after a failure. Complete symbols, except
# for the compiler's shared register-save helpers.
HEAP_WINDOWS = {
    "__riscv_save_12": [(0x40387760, 0x40387792)],
    "__riscv_save_0": [(0x40387794, 0x403877a0)],
    "__riscv_restore_12": [(0x403877a0, 0x403877c8)],
    "_Z11TfsSaveFilePKcPKhj": [(0x4203d5ce, 0x4203d648)],
    "_ZN2fs2FS4openEPKcS2_b": [(0x4208a02a, 0x4208a064)],
    "_ZN2fs4FileC2ESt10shared_ptrINS_8FileImplEE.lto_priv.0": [(0x420002f2, 0x42000328)],
    "_ZNK2fs4FilecvbEv": [(0x4208797c, 0x42087988)],
    "_ZNSt14__shared_countILN9__gnu_cxx12_Lock_policyE1EED2Ev.lto_priv.0": [(0x4207a808, 0x4207a812)],
    "_ZNSt14__shared_countILN9__gnu_cxx12_Lock_policyE1EEC2ERKS2_.isra.0": [(0x4207a8c6, 0x4207a8d6)],
    "_ZNSt16_Sp_counted_baseILN9__gnu_cxx12_Lock_policyE1EE10_M_releaseEv": [(0x420002a6, 0x420002f2)],
    "_ZNSt16_Sp_counted_baseILN9__gnu_cxx12_Lock_policyE1EEC2Ev.lto_priv.0": [(0x4207d038, 0x4207d062)],
    "_ZNSt16_Sp_counted_baseILN9__gnu_cxx12_Lock_policyE1EED2Ev.lto_priv.0": [(0x4207cfcc, 0x4207cfdc)],
    "_ZN9__gnu_cxx12__atomic_addEPVii": [(0x42144eea, 0x42144eee)],
    "_ZN7VFSImpl4openEPKcS1_b": [(0x420c19ee, 0x420c1b46)],
    "_ZSt11make_sharedI11VFSFileImplJRP7VFSImplRPcRPKcEESt10shared_ptrIT_EDpOT0_":
        [(0x420bce10, 0x420bce64)],
    "_ZN11VFSFileImplC2EP7VFSImplPKcS3_": [(0x420bca50, 0x420bcb72)],
    "_ZN11VFSFileImplcvbEv": [(0x420bbd14, 0x420bbd28)],
    "_ZN11VFSFileImpl5closeEv": [(0x420bcbbe, 0x420bcc04)],
    "_ZN11VFSFileImplD2Ev": [(0x420bcc04, 0x420bcc10)],
    "_ZNSt23_Sp_counted_ptr_inplaceI11VFSFileImplSaIvELN9__gnu_cxx12_Lock_policyE1EE10_M_disposeEv":
        [(0x420bbd6a, 0x420bbd72)],
    "_ZNSt23_Sp_counted_ptr_inplaceI11VFSFileImplSaIvELN9__gnu_cxx12_Lock_policyE1EE10_M_destroyEv":
        [(0x420bce94, 0x420bceb6)],
    "_ZNSt23_Sp_counted_ptr_inplaceI11VFSFileImplSaIvELN9__gnu_cxx12_Lock_policyE1EED2Ev":
        [(0x420bce64, 0x420bce72)],
    "_Znwj": [(0x4214533e, 0x42145388)],
    "_ZdlPvj": [(0x42145042, 0x42145044)],
    "_ZdlPv": [(0x42145576, 0x4214557e)],
    "pthread_mutex_init": [(0x420cb8bc, 0x420cb924)],
    "malloc": [(0x4038aaa2, 0x4038aaa6)],
    "calloc": [(0x4038aaae, 0x4038aae0)],
    "strdup": [(0x4214d208, 0x4214d242)],
    "memcpy": [(0x4038ab20, 0x4038abf2)],
    "memcmp": [(0x4038aae2, 0x4038ab1e)],
    "fopen": [(0x4214f000, 0x4214f038)],
    "__stdio_flags": [(0x4214f420, 0x4214f478)],
    "open": [(0x420cb52e, 0x420cb55c)],
    "stat": [(0x420cb59a, 0x420cb5a4)],
    "esp_vfs_open": [(0x420d3644, 0x420d3732)],
    "esp_vfs_stat": [(0x420d3a58, 0x420d3ab2)],
    "get_vfs_for_path": [(0x420d35ba, 0x420d3644)],
    "translate_path": [(0x420d309a, 0x420d30d0)],
    "vfs_littlefs_open": [(0x4210954c, 0x42109724)],
    "vfs_littlefs_stat": [(0x42108e30, 0x42108ed2)],
    "lfs_errno_remap": [(0x42108872, 0x42108910)],
    "sem_take.isra.0": [(0x42108aa4, 0x42108aaa)],
    "sem_give.isra.0": [(0x42108aa0, 0x42108aa4)],
    "xQueueTakeMutexRecursive": [(0x4215fb68, 0x4215fb9e)],
    "xQueueGiveMutexRecursive": [(0x4215f7ea, 0x4215f822)],
    "xTaskGetCurrentTaskHandle": [(0x421606a8, 0x421606b2)],
}
# Calls that TasmotaHeapFailure.lean answers with a stated contract.
HEAP_BOUNDARIES = {
    "strlen": 0x40000374, "memset": 0x40000354, "snprintf": 0x4214f478,
    "heap_caps_malloc_default": 0x403818fc, "free": 0x4038aaaa,
    "xQueueCreateMutex": 0x4215f4b0, "pthread_mutex_destroy": 0x420cb968,
    "_ZN9__gnu_cxx18__exchange_and_addEPVii": 0x42144e26,
    "xQueueSemaphoreTake": 0x4215fa32, "xQueueGenericSend": 0x4215f678,
    "lfs_stat": 0x4210d51c, "lfs_getattr": 0x4210d57a,
    "lfs_file_opencfg": 0x4210d60a, "_Z6AddLogjPKcz": 0x42002040,
}
ROM = {"strlcpy", "strlen", "memset"}  # absolute symbols
# Constants read by that code. The first group is in flash. The driver tables
# are initialized RAM, so later writes to them are not excluded by this check.
HEAP_ROM = {
    0x3c1e4170: (32, "vtable for LittleFSImpl"),
    0x3c1e39f8: (80, "vtable for VFSFileImpl"),
    0x3c1e3a50: (20, "vtable for its shared_ptr control block"),
    0x3c1e77ac: (12, "/.settings"),
    0x3c1ed618: (8, "%s%s"),
    0x3c2061a4: (4, "w"),
    0x3c1e79c0: (4, "empty mount point"),
}
HEAP_RAM = {
    0x3fc8d81c: (48, "s_vfs_littlefs"),
    0x3fc8d84c: (64, "s_vfs_littlefs_dir"),
}
# Reviewed contents: C strings and the slots that lead back into the table.
HEAP_EXPECTED = {
    0x3c1e77ac: b"/.settings\0", 0x3c1ed618: b"%s%s\0", 0x3c2061a4: b"w\0", 0x3c1e79c0: b"\0",
    0x3c1e4170+8: (0x420c19ee).to_bytes(4, "little"),   # FSImpl::open
    0x3c1e39f8: (0x420bcc04).to_bytes(4, "little"),     # complete destructor
    0x3c1e39f8+0x4c: (0x420bbd14).to_bytes(4, "little"),  # operator bool
    0x3c1e3a50+8: (0x420bbd6a).to_bytes(4, "little"),   # _M_dispose
    0x3c1e3a50+12: (0x420bce94).to_bytes(4, "little"),  # _M_destroy
    0x3fc8d81c+0x14: (0x4210954c).to_bytes(4, "little"),  # vfs_littlefs_open
    0x3fc8d81c+0x2c: (0x3fc8d84c).to_bytes(4, "little"),  # directory table
    0x3fc8d84c: (0x42108e30).to_bytes(4, "little"),     # vfs_littlefs_stat
}


def constants(regions):
    """The exact bytes of every constant, in table order, from one image."""
    result = {}
    for table, wanted in ((HEAP_ROM, False), (HEAP_RAM, True)):
        for addr, (length, _) in table.items():
            found = [buf[addr-base:addr-base+length] for base, size, writable, buf in regions
                     if writable == wanted and base <= addr and addr+length <= base+size]
            require(len(found) == 1 and len(found[0]) == length,
                    f"missing TS-D open-path constant at {addr:#x}")
            result[addr] = bytes(found[0])
    for addr, data in HEAP_EXPECTED.items():
        base = max(b for b in result if b <= addr)
        require(result[base][addr-base:addr-base+len(data)] == data,
                f"changed TS-D open-path constant at {addr:#x}")
    return result


def literals(regions):
    for addr, data in DATA.items():
        found = [buf[addr-base:addr-base+len(data)] for base, size, writable, buf in regions
                 if not writable and base <= addr and addr+len(data) <= base+size]
        require(found == [data], f"changed TS-D persistence literal at {addr:#x}")


def render(chunks, namespace="TasmotaPersist", data=None):
    lines = ["import RV2Lean.C3Segments", "",
             "-- Generated by tools/firmware_persist.py from Tasmota v15.6.0 (GPL-3.0).",
             "-- https://github.com/arendst/Tasmota/tree/db3ae7e0276fdc38b7aeb241a2a8e33d8ffd6892",
             f"-- ELF {ELF_SHA256}", f"-- BIN {APP_SHA256}",
             f"namespace {namespace}", "open RV2Lean", "",
             "def window (pc : Nat) : Option C.Image :="]
    # A balanced PC dispatch tree and short leaves keep kernel replay from
    # repeatedly decoding long function prefixes. Each leaf begins on a
    # packet boundary established from the enclosing ELF symbol's entry.
    end = 0
    leaves = []
    for lo, hi, name, seq in sorted(chunks):
        require(end <= lo, f"overlapping TS-D persistence window at {lo:#x}")
        end = hi
        for index in range(0, len(seq), 4):
            leaf = seq[index:index+4]
            last, pkt = leaf[-1]
            leaves.append((leaf[0][0], last+len(pkt), name, leaf))

    def branch(nodes, pad):
        if len(nodes) > 1:
            mid = len(nodes) // 2
            lines.append(f"{pad}if pc < {nodes[mid][0]:#x} then")
            branch(nodes[:mid], pad + "  ")
            lines.append(f"{pad}else")
            branch(nodes[mid:], pad + "  ")
            return
        lo, hi, name, seq = nodes[0]
        lines.append(f"{pad}-- {name}")
        lines.append(f"{pad}if {lo:#x} ≤ pc && pc < {hi:#x} then")
        lines.append(f"{pad}  some ⟨{lo:#x}, {lo:#x}, [")
        for pc, data in seq:
            fmt = ".half 0x%02x 0x%02x" if len(data) == 2 else ".full (0x%02x, 0x%02x, 0x%02x, 0x%02x)"
            lines.append(f"{pad}    {fmt % tuple(data)}, -- {pc:#x}")
        lines.append(f"{pad}  ]⟩")
        lines.append(f"{pad}else none")

    branch(leaves, "  ")
    for name, table in (("flash", HEAP_ROM), ("drivers", HEAP_RAM)):
        if data is None:
            break
        lines += ["", f"-- Address and bytes{' of initialized RAM' if name == 'drivers' else ''}.",
                  f"def {name} : List (Nat × List Nat) := ["]
        for i, (addr, (_, note)) in enumerate(table.items()):
            rows = [", ".join(f"0x{v:02x}" for v in data[addr][j:j+16]) for j in range(0, len(data[addr]), 16)]
            lines += [f"  -- {note}", f"  ({addr:#x}, [" + ",\n    ".join(rows) +
                      ("]),"  if i+1 < len(table) else "])]")]
    return "\n".join(lines + ["", f"end {namespace}", ""])


def locations(regions):
    # Both initialized words are consulted on the ordinary dirty-save path.
    addr = 0x3fc8cc04
    words = [buf[addr-base:addr-base+8] for base, size, writable, buf in regions
             if writable and base <= addr and addr+8 <= base+size]
    require(words == [bytes.fromhex("00800c00" * 2)], "changed settings locations")


def heap_render(chunks, data):
    return render(chunks, "TasmotaPersist.Heap", data)


def extract(raw, binary, *, compare_build=False):
    """Packets of both tables and the open-path constants, or a rejection."""
    hashes = (None, None) if compare_build else (ELF_SHA256, APP_SHA256)
    identity = preflight(raw, binary, *hashes)
    elf = ELFFile(BytesIO(raw))
    symbols = Symbols(elf)
    readonly = [(s["sh_addr"], s["sh_size"], False, s.data()) for s in elf.iter_sections()
                if s["sh_type"] == "SHT_PROGBITS" and s["sh_flags"] & 7 == 2]
    initialized = [(s["sh_addr"], s["sh_size"], True, s.data()) for s in elf.iter_sections()
                   if s["sh_type"] == "SHT_PROGBITS" and s["sh_flags"] & 7 == 3]
    literals(readonly)
    locations(initialized)
    data = constants(readonly + initialized)
    entry = int(identity["entry"], 16)

    def offset(base, size):
        matches = [s["elf_offset"] + base - int(s["address"], 16)
                   for s in identity["executable_sections"]
                   if int(s["address"], 16) <= base and
                   base + size <= int(s["address"], 16) + s["size"]]
        require(len(matches) == 1, f"invalid executable span at {base:#x}")
        return matches[0]

    pos = offset(entry, 2)
    regions = inspect(binary, raw, entry, (entry, None, None, raw[pos:pos+2]), {})
    literals(regions)
    locations(regions)
    require(constants(regions) == data, "TS-D open-path constants differ between ELF and app")
    for name, addr in {**BOUNDARIES, **HEAP_BOUNDARIES}.items():
        start, size = symbols.select(name)
        require(start == addr and size > 0, f"changed boundary {name}")
        if name not in ROM:
            offset(start, size)

    def select(windows):
        chunks = []
        for name, ranges in windows.items():
            base, size = symbols.select(name)
            pos = offset(base, size)
            for lo, hi in ranges:
                chunks.append((lo, hi, name, packets(base, raw[pos:pos+size], lo, hi)))
        return chunks

    return select(WINDOWS), select(HEAP_WINDOWS), data


def check(raw, binary, table, heap_table=None, *, compare_build=False):
    chunks, heap, data = extract(raw, binary, compare_build=compare_build)
    require(render(chunks).encode() == table, "TS-D persistence instruction mismatch")
    if heap_table is None:
        heap_table = HEAP_TABLE.read_bytes()
    require(heap_render(heap, data).encode() == heap_table, "TS-D open-path instruction or constant mismatch")
    gate = "TS-D-persistence-window-comparison" if compare_build else "TS-D-persistence-exact-pair"
    return {"gate": gate, "elf_sha256": digest(raw),
            "same_pair": (digest(raw), digest(binary)) == (ELF_SHA256, APP_SHA256),
            "app_sha256": digest(binary), "table_sha256": digest(table),
            "windows": len(chunks), "packets": sum(len(c[3]) for c in chunks),
            "call_boundaries": len(BOUNDARIES), "literals": len(DATA),
            "open_path": {"table_sha256": digest(heap_table), "windows": len(heap),
                          "packets": sum(len(c[3]) for c in heap),
                          "functions": len(HEAP_WINDOWS), "call_boundaries": len(HEAP_BOUNDARIES),
                          "constants": len(data)},
            "application_guarantees_closed": 0}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("app", type=Path)
    parser.add_argument("--compare-build", action="store_true",
                        help="compare windows and boundaries on a different paired rebuild")
    args = parser.parse_args()
    try:
        result = check(args.elf.read_bytes(), args.app.read_bytes(), TABLE.read_bytes(),
                       compare_build=args.compare_build)
    except (OSError, ValueError, ELFError) as exc:
        parser.exit(2, f"TS-D persistence rejected: {exc}\n")
    print(json.dumps(result, indent=2))
