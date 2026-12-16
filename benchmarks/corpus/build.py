"""Rebuild RV32IM function images from locked upstream projects."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess as sp

from elftools.elf.elffile import ELFFile

HERE = Path(__file__).resolve().parent
OUT = HERE / "build"
SRC = OUT / "src"
PROJECTS = json.loads((HERE / "projects.json").read_text())
PICO = Path(os.environ.get("PICO", "/usr/lib/picolibc/riscv64-unknown-elf"))
CC = ["clang-19", "--target=riscv32-unknown-elf", "-march=rv32im", "-mabi=ilp32",
      "-Os", "-ffreestanding", "-ffunction-sections", "-fdata-sections", "-DNDEBUG",
      "-isystem", str(PICO / "include")]
POOL = int(os.environ.get("JOBS", 5))


def fetch(key, projects=PROJECTS):
    project = projects[key]
    d = SRC / key
    if not d.exists():
        sp.run(["git", "init", "-q", d], check=True)
        sp.run(["git", "-C", d, "fetch", "--depth=1", "https://github.com/" +
                project["repo"] + ".git", project["revision"]], check=True)
        sp.run(["git", "-C", d, "checkout", "--detach", "-q", "FETCH_HEAD"], check=True)
    def git(*args):
        return sp.check_output(["git", "-C", d, *args], text=True).strip()
    if git("rev-parse", "HEAD") != project["revision"] or git("status", "--porcelain", "--ignored"):
        raise SystemExit(f"Expected clean pinned tree in {d}")


def sources(key, directory):
    config = {
        "lvgl": ("src/**/*.c", ["-DLV_CONF_SKIP"]),
        "mbedtls": ("library/*.c", ["-Iinclude"]),
        "zstd": ("lib/common/*.c lib/compress/*.c lib/decompress/*.c lib/dictBuilder/*.c",
                 ["-DZSTD_DISABLE_ASM", "-Ilib", "-Ilib/common"]),
        "lz4": ("lib/*.c", []),
        "zlib": ("adler32.c compress.c crc32.c deflate.c infback.c inffast.c inflate.c inftrees.c trees.c uncompr.c zutil.c", ["-DZ_SOLO"]),
        "cJSON": ("cJSON.c cJSON_Utils.c", []),
        "lua": ("l*.c", []),
        "littlefs": ("lfs.c lfs_util.c", ["-DLFS_NO_DEBUG", "-DLFS_NO_WARN", "-DLFS_NO_ERROR"]),
        "nanopb": ("pb_*.c", ["-I."]),
        "libtommath": ("bn_*.c", []),
        "libyaml": ("src/*.c", ["-Iinclude", '-DYAML_VERSION_STRING="0.2.5"',
                                "-DYAML_VERSION_MAJOR=0", "-DYAML_VERSION_MINOR=2", "-DYAML_VERSION_PATCH=5"]),
        "libpng": ("png*.c", ["-I../zlib", "-I" + str(directory)]),
        "u8g2": ("csrc/*.c", []),
        "freetype": ("src/base/ft*.c src/cache/ftcache.c src/sfnt/sfnt.c src/truetype/truetype.c "
                     "src/psnames/psnames.c src/psaux/psaux.c src/raster/raster.c src/smooth/smooth.c "
                     "src/cff/cff.c src/autofit/autofit.c src/pshinter/pshinter.c",
                     ["-DFT2_BUILD_LIBRARY", "-Iinclude"]),
    }
    if key == "libpng":
        shutil.copyfile(SRC / key / "scripts/pnglibconf.h.prebuilt", directory / "pnglibconf.h")
    patterns, flags = config[key]
    skip = {"lua.c","ltests.c","pngtest.c","u8g2_fonts.c","u8x8_fonts.c","ftbase.c","ftdebug.c",
            "entropy_poll.c","net_sockets.c","timing.c","x509_crt.c"}
    paths = sorted(p.relative_to(SRC/key) for pat in patterns.split() for p in (SRC/key).glob(pat)
                   if p.name not in skip)
    return paths, flags


def compile_lib(key, source_spec=sources):
    directory = OUT / key
    directory.mkdir(parents=True, exist_ok=True)
    paths, flags = source_spec(key, directory)
    def compile_file(p):
        obj = directory / (str(p).replace("/", "_") + ".o")
        run = sp.run([*CC, *flags, "-c", p, "-o", obj], cwd=SRC/key, capture_output=True, text=True)
        if run.returncode:
            print(key,p,run.stderr[:330],flush=True)
            return None
        return obj
    with ThreadPoolExecutor(POOL) as pool:
        objects = list(pool.map(compile_file, paths))
    if None in objects:
        raise RuntimeError(f"Compilation failed in {key}")
    lib = directory / "lib.a"
    lib.unlink(missing_ok=True)
    sp.run(["llvm-ar-19","rcsD",lib,*objects],check=True)
    candidates = []
    for p,obj in zip(paths,objects):
        with obj.open("rb") as f:
            elf = ELFFile(f)
            table = elf.get_section_by_name(".symtab")
            if not table:
                continue
            for sym in table.iter_symbols():
                if (sym["st_info"]["bind"] == "STB_GLOBAL" and sym["st_info"]["type"] == "STT_FUNC"
                        and 16 <= sym["st_size"] <= 256):
                    section = elf.get_section(sym["st_shndx"])
                    a = sym["st_value"]
                    body = section.data()[a:a+sym["st_size"]]
                    candidates.append([str(p),sym.name,sha256(body).hexdigest()])
    (directory/"candidates.json").write_text(json.dumps(candidates))
    print(key,len(candidates),'global candidates',len(set(x[2] for x in candidates)),'unique',flush=True)

def link(key,only=None):
    d = OUT/key
    gcc = sp.check_output(["riscv64-unknown-elf-gcc", "-march=rv32im", "-mabi=ilp32",
                           "-print-libgcc-file-name"], text=True).strip()
    lib = PICO/"lib/rv32im/ilp32"
    (d/"images").mkdir(exist_ok=True)
    candidates = json.loads((d/"candidates.json").read_text())
    if only is not None:
        candidates = [row for row in candidates if row[1] in only]
    def build_one(row):
        path,name,objhash = row
        dest = d/"images"/(name+".elf")
        cmd = ["ld.lld-19","--threads=1","-m","elf32lriscv","--gc-sections","--build-id=none",
               "-Ttext=0x20000","-u",name,"-e",name, d/"lib.a",lib/"libc.a",lib/"libm.a",gcc,"-o",dest]
        run = sp.run(cmd,capture_output=True,text=True)
        if run.returncode:
            if "undefined symbol:" not in run.stderr:
                raise RuntimeError(run.stderr[:450])
            return None
        raw = dest.read_bytes()
        with dest.open("rb") as f:
            elf = ELFFile(f)
            if any(seg["p_type"] == "PT_TLS" for seg in elf.iter_segments()):
                return None
            table = elf.get_section_by_name(".symtab")
            strings = elf.get_section(table["sh_link"]).data()
            prefix = name.encode() + b"\x00"
            (address,size,index), = [(a,n,i) for k,a,n,t,_,i in
                struct.iter_unpack("<IIIBBH",table.data())
                if a == elf["e_entry"] and t in (0x02,0x12) and strings.startswith(prefix,k)]
            if size < 16 or size > 256 or size%4:
                return None
            section = elf.get_section(index)
            start = address - section["sh_addr"]
            code = section.data()[start:start+size]
            assert len(code)==size and address==elf["e_entry"] and elf["e_flags"] == 0
            return dict(project=key,source=path,symbol=name,address=address,bytes=size,
                        sha256=sha256(raw).hexdigest(),code=sha256(code).hexdigest(),obj=objhash)
    if len({name for _,name,_ in candidates}) != len(candidates):
        raise RuntimeError(f"Duplicate symbols in {key}")
    with ThreadPoolExecutor(POOL) as pool:
        rows = [r for r in pool.map(build_one,candidates) if r]
    if only is None:
        (d/"images/linked.json").write_text(json.dumps(rows))
    print(key,len(rows),"linked",len(set(r["obj"] for r in rows)),"distinct objects",flush=True)


def sample():
    seen = {k:set() for k in ("symbol","obj","code","sha256")}
    result = {}
    def order(row):
        return sha256(f"rv2lean-v1/{row['project']}/{row['symbol']}".encode()).digest()
    for split,count in (("dev",800),("test",200)):
        buckets = {}
        for key,spec in sorted(PROJECTS.items()):
            if spec["split"] == split:
                rows = json.loads((OUT/key/"images/linked.json").read_text())
                buckets[key] = iter(sorted(rows,key=order))
        picked = []
        while len(picked) < count:
            before = len(picked)
            for bucket in buckets.values():
                if len(picked) == count:
                    break
                for row in bucket:
                    if any(row[k] in seen[k] for k in seen):
                        continue
                    for k in seen:
                        seen[k].add(row[k])
                    picked.append(row)
                    break
            if len(picked) == before:
                raise RuntimeError(f"Only {before} eligible {split} functions")
        result[split] = sorted(picked,key=order)
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write",action="store_true",help="initialize a new corpus, refusing to overwrite")
    parser.add_argument("--sample-only",action="store_true",help="reuse previously linked candidate inventories")
    args = parser.parse_args()
    if not args.sample_only:
        for key in PROJECTS:
            fetch(key)
            compile_lib(key)
            link(key)
    for split, rows in sample().items():
        path = HERE/(split+".jsonl")
        encoded = "".join(json.dumps(r,sort_keys=True,separators=(",",":"))+"\n" for r in rows)
        if args.write:
            with path.open("x") as f:
                f.write(encoded)
        if path.read_text() != encoded:
            raise SystemExit(f"Drift from locked {path.name}")
        print(split,len(rows),sha256(encoded.encode()).hexdigest())


if __name__ == "__main__":
    main()
