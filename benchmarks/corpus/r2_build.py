#!/usr/bin/env python3
"""Choose ten new projects, build them and lock 300 functions, without RV2Lean.

    python3 benchmarks/corpus/r2_build.py --choose --write   # once, before the freeze
    python3 benchmarks/corpus/r2_build.py                    # rebuild all and compare
    python3 benchmarks/corpus/r2_build.py --images --shard I/N   # only the sampled images

The rules are in R2-PROTOCOL.md. Candidates come from r2-candidates.json. This
file only compiles and links. It imports nothing that decodes an instruction.
"""
import argparse
import hashlib
import json
import re
import subprocess

import blind_build
import build
import check
import fresh
import unseen_build

CANDIDATES = build.HERE/"r2-candidates.json"
CHOICE = build.HERE/"r2-projects.json"
MANIFEST = build.HERE/"r2.jsonl"
EARLIER = ("dev","test","fresh","blind","unseen")
KEYS = ("obj","symbol","code","sha256")
EACH = 30


def sha(text):
    return hashlib.sha256(text.encode()).hexdigest()


def listed(root, name, pattern):
    """The C files that the project's own build file names."""
    return re.findall(pattern,(root/name).read_text(),re.M)


def filled(root, template, values, default="0"):
    """The project's own header template with every @NAME@ filled in."""
    text = (root/template).read_text()
    text = re.sub(r"^#cmakedefine +(\w+)(.*)$",
                  lambda m: f"#define {m[1]}{m[2]}" if m[1] in values else f"/* #undef {m[1]} */",text,flags=re.M)
    return re.sub(r"@(\w+)@",lambda m: str(values.get(m[1],default)),text)


class Unbuildable(Exception):
    """The library cannot be built from its sources, include paths and configuration headers alone."""


def recipe(key, root):
    """Source files, flags and configuration headers. No source is edited and no project program is run."""
    if key == "heatshrink":
        return ["heatshrink_encoder.c","heatshrink_decoder.c"], [], {}
    if key == "bzip2":
        names = re.search(r"^OBJS= (.*?)\n\n",(root/"Makefile").read_text(),re.M|re.S)[1]
        return [n+".c" for n in re.findall(r"(\w+)\.o",names)], [], {}
    if key == "xz":
        # liblzma with every coder, without threads, small tables or assembler.
        skip = r"_(tablegen|small|mt)\.c$|/(outqueue|hardware_cputhreads)\.c$"
        names = [str(p.relative_to(root)) for p in root.glob("src/liblzma/*/*.c") if not re.search(skip,str(p))]
        coders = "LZMA1 LZMA2 DELTA X86 ARM ARMTHUMB ARM64 POWERPC IA64 SPARC RISCV".split()
        on = [f"HAVE_{d}_{c}" for d in ("ENCODER","DECODER") for c in coders]+["HAVE_MF_"+m for m in "HC3 HC4 BT2 BT3 BT4".split()]
        on += ["HAVE_ENCODERS","HAVE_DECODERS","HAVE_LZIP_DECODER","HAVE_CHECK_CRC32","HAVE_CHECK_CRC64","HAVE_CHECK_SHA256","HAVE_INTERNAL_SHA256",
               "HAVE_STDBOOL_H","HAVE__BOOL","HAVE_INTTYPES_H","HAVE_STDINT_H","HAVE_LIMITS_H","HAVE_STRING_H","HAVE_VISIBILITY","ASSUME_RAM 128"]
        return [*names,"src/common/tuklib_cgroup.c","src/common/tuklib_physmem.c"], [
            "-DHAVE_CONFIG_H","-DTUKLIB_SYMBOL_PREFIX=lzma_","-Isrc/liblzma/api","-Isrc/common",
            *("-Isrc/liblzma/"+d for d in "common check lz rangecoder lzma delta simple".split())], {
            "config.h": "".join(f"#define {n if ' ' in n else n+' 1'}\n" for n in on)+
                        '#define PACKAGE_NAME "XZ Utils"\n#define PACKAGE_URL ""\n#define PACKAGE_BUGREPORT ""\n'}
    if key == "cifra":
        names = re.search(r"^SOURCES = (.*?)\n\n",(root/"src/Makefile").read_text(),re.M|re.S)[1]
        return ["src/"+n+".c" for n in re.findall(r"(\w+)\.o",names)], ["-Isrc","-Isrc/ext"], {}
    if key == "tinyaes":
        return ["aes.c"], [], {}
    if key == "libsodium":
        blocks = re.findall(r"^libsodium_la_SOURCES \+?= \\\n((?:.*\\\n)*.*)",(root/"src/libsodium/Makefile.am").read_text(),re.M)
        names = {n for b in blocks for n in re.findall(r"[\w/.-]+\.c\b",b) if not re.search(r"/(sandy2x|xmm6)/",n)}  # these two need x86 assembler
        major, minor = (re.search(rf"^SODIUM_LIBRARY_VERSION_{x}=(\d+)$",(root/"configure.ac").read_text(),re.M)[1] for x in ("MAJOR","MINOR"))
        return ["src/libsodium/"+n for n in names], [
            "-DCONFIGURED=1","-DSODIUM_STATIC","-DNATIVE_LITTLE_ENDIAN=1","-DDEV_MODE=0","-Isrc/libsodium/include/sodium","-Isrc/libsodium/include"], {
            "version.h": filled(root,"src/libsodium/include/sodium/version.h.in",
                                {"VERSION":"1.0.23","SODIUM_LIBRARY_VERSION_MAJOR":major,"SODIUM_LIBRARY_VERSION_MINOR":minor,"SODIUM_LIBRARY_MINIMAL_DEF":""})}
    if key == "jansson":
        names = re.search(r"^libjansson_la_SOURCES = (.*?)\n\n",(root/"src/Makefile.am").read_text(),re.M|re.S)[1]
        return ["src/"+n for n in re.findall(r"\w+\.c",names)], ["-DHAVE_STDINT_H","-Isrc","-Iandroid"], {}
    if key == "corejson":
        return listed(root,"jsonFilePaths.cmake",r"/(source/\w+\.c)"), ["-Isource/include"], {}
    if key == "libcoap":
        return listed(root,"CMakeLists.txt",r"^ +(?:PRIVATE )?\$\{CMAKE_CURRENT_LIST_DIR\}/(src/\w+\.c)$"), ["-Iinclude"], {
            "coap_config.h": "#define PACKAGE_NAME \"libcoap\"\n#define PACKAGE_VERSION \"4.3.5b\"\n#define PACKAGE_STRING \"libcoap 4.3.5b\"\n"
                             "#define PACKAGE_URL \"\"\n#define PACKAGE_BUGREPORT \"\"\n"
                             "#define COAP_CLIENT_SUPPORT 1\n#define COAP_SERVER_SUPPORT 1\n#define COAP_IPV4_SUPPORT 1\n#define COAP_IPV6_SUPPORT 1\n"
                             "#define COAP_DISABLE_TCP 0\n#define HAVE_LIMITS_H 1\n#define HAVE_STDLIB_H 1\n#define HAVE_STRING_H 1\n#define HAVE_STRINGS_H 1\n"
                             "#define HAVE_TIME_H 1\n#define HAVE_SYS_TIME_H 1\n#define HAVE_SYS_TYPES_H 1\n#define HAVE_UNISTD_H 1\n#define HAVE_ERRNO_H 1\n"
                             "#define HAVE_INTTYPES_H 1\n#define HAVE_STRNLEN 1\n#define HAVE_STRCASECMP 1\n#define HAVE_MALLOC 1\n",
            "coap3/coap_defines.h": "#define COAP_SERVER_SUPPORT 1\n#define COAP_CLIENT_SUPPORT 1\n"}
    if key == "libsrtp":
        names = listed(root,"CMakeLists.txt",r"^ +((?:srtp|crypto)/\S+\.c)$")
        return [n for n in names if not re.search(r"_(ossl|mbedtls|nss)\.c$",n)], ["-DHAVE_CONFIG_H","-Iinclude","-Icrypto/include"], {
            "config.h": filled(root,"config_in_cmake.h",{**dict.fromkeys(
                "HAVE_BYTESWAP_H HAVE_INTTYPES_H HAVE_STDINT_H HAVE_STDLIB_H HAVE_SYS_TYPES_H HAVE_UNISTD_H HAVE_UINT8_T HAVE_UINT16_T "
                "HAVE_UINT32_T HAVE_UINT64_T HAVE_INT32_T HAVE_INLINE HAVE___INLINE PACKAGE_VERSION PACKAGE_STRING".split(),"1"),
                "PACKAGE_VERSION":"2.8.3","PACKAGE_STRING":"libsrtp2 2.8.3",
                "SIZEOF_UNSIGNED_LONG_CODE":"#define SIZEOF_UNSIGNED_LONG 4",
                "SIZEOF_UNSIGNED_LONG_LONG_CODE":"#define SIZEOF_UNSIGNED_LONG_LONG 8"})}
    if key == "coremqtt":
        return listed(root,"mqttFilePaths.cmake",r"/(source/\w+\.c)\""), ["-DMQTT_DO_NOT_USE_CUSTOM_CONFIG","-Isource/include","-Isource/interface"], {}
    if key == "cares":
        names = re.search(r"^CSOURCES *= *(?:\\\n)?((?:.*\\\n)*.*)",(root/"src/lib/Makefile.inc").read_text(),re.M)[1]
        have = "".join(f"#define HAVE_{h}_H 1\n" for h in "ERRNO SYS_TYPES SYS_STAT SYS_TIME TIME UNISTD FCNTL LIMITS STDINT STRINGS MALLOC".split())
        return ["src/lib/"+n for n in re.findall(r"[\w/]+\.c",names)], ["-DHAVE_CONFIG_H=1","-DCARES_BUILDING_LIBRARY","-DCARES_STATICLIB",
                                                                       "-Iinclude","-Isrc/lib","-Isrc/lib/include"], {
            "ares_config.h": have+"#define HAVE_STRUCT_TIMEVAL 1\n",
            "ares_build.h": "#define CARES_HAVE_SYS_TYPES_H\n#define CARES_TYPEOF_ARES_SSIZE_T int\ntypedef int ares_ssize_t;\n"}
    if key == "picohttpparser":
        return ["picohttpparser.c"], [], {}
    if key == "nghttp2":
        names = re.search(r"^set\(NGHTTP2_SOURCES\n(.*?)\)",(root/"lib/CMakeLists.txt").read_text(),re.M|re.S)[1]
        return ["lib/"+n for n in re.findall(r"[\w/]+\.c",names)], ["-DHAVE_CONFIG_H","-DBUILDING_NGHTTP2","-DNGHTTP2_STATICLIB","-Ilib/includes","-Ilib"], {
            "config.h": "#define NOTHREADS 1\n#define HAVE_ARPA_INET_H 1\n#define HAVE_FCNTL_H 1\n#define HAVE_INTTYPES_H 1\n#define HAVE_LIMITS_H 1\n#define HAVE_TIME_H 1\n#define HAVE_UNISTD_H 1\n",
            "nghttp2/nghttp2ver.h": filled(root,"lib/includes/nghttp2/nghttp2ver.h.in",{"PACKAGE_VERSION":"1.72.0","PACKAGE_VERSION_NUM":"0x014800"})}
    if key == "utf8proc":
        return ["utf8proc.c"], ["-DUTF8PROC_STATIC"], {}
    if key == "tinyregex":
        return ["re.c"], [], {}
    if key == "pcre2":
        names = listed(root,"CMakeLists.txt",r"^  (src/pcre2_\w+\.c)$")
        have = "ASSERT INTTYPES LIMITS STDINT STDIO STDLIB STRINGS STRING SYS_STAT SYS_TYPES UNISTD WCHAR".split()
        # The project's build copies its default character tables. They are data, compiled from build/pcre2/config.
        return [*dict.fromkeys(names),"../../pcre2/config/pcre2_chartables.c"], [
            "-DHAVE_CONFIG_H","-DPCRE2_CODE_UNIT_WIDTH=8","-DPCRE2_STATIC","-DSUPPORT_UNICODE",*(f"-DHAVE_{h}_H=1" for h in have),"-Isrc"], {
            "config.h": (root/"src/config.h.generic").read_text(),"pcre2.h": (root/"src/pcre2.h.generic").read_text(),
            "pcre2_chartables.c": (root/"src/pcre2_chartables.c.dist").read_text()}
    if key == "liquid":
        names = listed(root,"CMakeLists.txt",r"^ +(src/\S+\.c)\)?$")
        names = [n for n in names if not re.search(r"\.(mmx|sse\w*|avx\w*|neon|av|amx\w*)\.c$",n) and "/tests/" not in n and "/bench/" not in n]
        # ENABLE_LOGGING=OFF is the project's own option. Its logger needs timespec_get, which picolibc lacks.
        return names, ["-DLIQUID_COLOR_ENABLE","-DLIQUID_LOG_LEVEL_COMPILE=0","-Iinclude"], {
            "liquid.config.h": filled(root,"cmake/liquid.config.h.in",{"PROJECT_VERSION":"1.8.4","ENABLE_COLOR":1,"BUILD_ENV":"cmake"})}
    if key == "openjpeg":
        names = listed(root,"src/lib/openjp2/CMakeLists.txt",r"^  \$\{CMAKE_CURRENT_SOURCE_DIR\}/(\w+\.c)$")
        return ["src/lib/openjp2/"+n for n in names], ["-Isrc/lib/openjp2"], {
            "opj_config.h": filled(root,"src/lib/openjp2/opj_config.h.cmake.in",
                                   {"OPENJPEG_VERSION_MAJOR":2,"OPENJPEG_VERSION_MINOR":5,"OPENJPEG_VERSION_BUILD":4}),
            "opj_config_private.h": filled(root,"src/lib/openjp2/opj_config_private.h.cmake.in",{"PACKAGE_VERSION":"2.5.4","OPJ_HAVE_MALLOC_H":1})}
    if key == "libjpegturbo":
        text = (root/"CMakeLists.txt").read_text()
        names = re.findall(r"src/[\w/-]+\.c",re.search(r"^set\(JPEG_SOURCES (.*?)\)",text,re.M|re.S)[1])
        on = {**dict.fromkeys(("C_ARITH_CODING_SUPPORTED","D_ARITH_CODING_SUPPORTED","HAVE_BUILTIN_CTZL"),1),"JPEG_LIB_VERSION":62,"VERSION":"3.2.2",
              "LIBJPEG_TURBO_VERSION_NUMBER":3002002,"BUILD":"","HIDDEN":'__attribute__((visibility("hidden")))',"INLINE":"__inline__ __attribute__((always_inline))",
              "THREAD_LOCAL":"__thread","CMAKE_PROJECT_NAME":"libjpeg-turbo","SIZE_T":4,"SIMD_ARCHITECTURE":"NONE","COPYRIGHT_YEAR":"1991-2026"}
        return [*names,"src/jaricom.c","src/jcarith.c","src/jdarith.c"], ["-Isrc"], {
            n: filled(root,f"src/{n}.in",on) for n in ("jconfig.h","jconfigint.h","jversion.h")}
    if key == "libmodbus":
        names = re.search(r"^libmodbus_la_SOURCES = (.*?)\n\n",(root/"src/Makefile.am").read_text(),re.M|re.S)[1]
        return ["src/"+n for n in re.findall(r"[\w-]+\.c",names)], ["-Isrc"], {
            "config.h": "#define HAVE_BYTESWAP_H 1\n#define HAVE_ERRNO_H 1\n#define HAVE_FCNTL_H 1\n#define HAVE_LIMITS_H 1\n#define HAVE_STDINT_H 1\n"
                        "#define HAVE_STRING_H 1\n#define HAVE_SYS_TIME_H 1\n#define HAVE_SYS_TYPES_H 1\n#define HAVE_TERMIOS_H 1\n#define HAVE_TIME_H 1\n"
                        "#define HAVE_UNISTD_H 1\n#define HAVE_STRLCPY 1\n#define HAVE_DECL_TIOCSRS485 0\n#define HAVE_DECL_TIOCM_RTS 0\n",
            "modbus-version.h": filled(root,"src/modbus-version.h.in",{"LIBMODBUS_VERSION":"3.2.0","LIBMODBUS_VERSION_MAJOR":3,
                                                                      "LIBMODBUS_VERSION_MINOR":2,"LIBMODBUS_VERSION_MICRO":0})}
    if key == "libcanard":
        return ["libcanard/canard.c"], ["-Ilibcanard","-Ilib/cavl2"], {}
    if key == "canopennode":
        # The project's Makefile for a blank CAN device, without its main program.
        names = listed(root,"example/Makefile",r"^\t\$\((?:DRV|CANOPEN|APPL)_SRC\)/(\S+\.c)")
        return [n if (root/n).exists() else "example/"+n for n in names if n != "main_blank.c"], ["-Iexample","-I."], {}
    if key == "wren":
        return sorted(str(p.relative_to(root)) for p in root.glob("src/*/*.c")), ["-Isrc/include","-Isrc/vm","-Isrc/optional"], {}
    if key == "mruby":
        raise Unbuildable("its symbol headers come only from running its own Ruby build program")
    raise ValueError(f"no recipe for {key}")


def sources(key, directory):
    paths, flags, generated = recipe(key,build.SRC/key)
    for name,text in generated.items():
        path = directory/"config"/name
        path.parent.mkdir(parents=True,exist_ok=True)
        path.write_text(text)
    if generated: flags = [*flags,"-I"+str(directory/"config")]
    return sorted(build.Path(p) for p in paths), flags


def earlier():
    """Values of every function in an earlier split."""
    seen = {k:set() for k in KEYS}
    for name in EARLIER:
        for line in (build.HERE/(name+".jsonl")).read_text().splitlines():
            for k in KEYS: seen[k].add(json.loads(line)[k])
    return seen


def fits(row, seen):
    """Take a function unless its name, object code, linked code or ELF was seen."""
    if any(row[k] in seen[k] for k in KEYS): return False
    for k in KEYS: seen[k].add(row[k])
    return True


def rank(row):
    return hashlib.sha256(f"rv2lean-r2-v1/{row['project']}/{row['symbol']}".encode()).digest()


def linked(key):
    return sorted(json.loads((build.OUT/key/"images/linked.json").read_text()),key=rank)


def overlap(candidates):
    used = {p["repo"].lower() for s in (build,fresh,blind_build,unseen_build) for p in s.PROJECTS.values()}
    data = json.loads(CANDIDATES.read_text())
    used |= {r.lower() for r in data["used_elsewhere"]}|{r["repo"].lower() for r in data["replaced"]}
    repos = [c["repo"].lower() for c in candidates]
    check.require(len(set(repos)) == len(repos) and not set(repos) & used,"project overlap")


def attempt(key, spec):
    """Build one candidate. Return its number of eligible functions, or why it does not build."""
    build.fetch(key,{key:spec})
    directory = build.OUT/key
    directory.mkdir(parents=True,exist_ok=True)
    try:
        paths, flags = sources(key,directory)
    except Unbuildable as error:
        return 0, str(error)
    failed, first = [], ""
    for p in paths:
        run = subprocess.run([*build.CC,*flags,"-fsyntax-only",p],cwd=build.SRC/key,capture_output=True,text=True)
        if run.returncode:
            failed.append(str(p))
            first = first or next(x for x in run.stderr.splitlines() if "error:" in x)
    if failed:
        return 0, f"{len(failed)} of {len(paths)} library files do not compile. First error: "+first.replace(str(build.OUT)+"/","")
    build.compile_lib(key,sources)
    build.link(key)
    seen = earlier()
    return sum(fits(r,seen) for r in linked(key)), ""


def choose():
    """Take the first candidate of each domain, in hash order, that builds and has 30 eligible functions."""
    data = json.loads(CANDIDATES.read_text())
    candidates = data["candidates"]
    overlap(candidates.values())
    order = sorted(candidates,key=lambda k: sha("rv2lean-r2-v1/"+candidates[k]["repo"].lower()))
    chosen, skipped = {}, []
    def take(key, domain):
        spec = candidates[key]
        count, reason = attempt(key,spec)
        if count < EACH:
            reason = reason or f"only {count} eligible functions"
            skipped.append(dict(project=key,repo=spec["repo"],domain=spec["domain"],reason=reason))
            print("skip",key,reason,flush=True)
            return False
        chosen[key] = dict(domain=domain,repo=spec["repo"],release=spec["release"],revision=spec["revision"],licence=spec["licence"],eligible=count)
        print("take",key,count,flush=True)
        return True
    empty = []
    for domain in data["domains"]:
        if not any(take(k,domain) for k in order if candidates[k]["domain"] == domain): empty.append(domain)
    for domain in empty:
        done = set(chosen)|{s["project"] for s in skipped}
        check.require(any(take(k,candidates[k]["domain"]) for k in order if k not in done),"no candidate left")
    return dict(chosen=dict(sorted(chosen.items())),skipped=skipped)


def sample():
    projects = json.loads(CHOICE.read_text())["chosen"]
    overlap(projects.values())
    check.require(len(projects) == 10,"ten projects")
    seen, buckets, rows = earlier(), {k:iter(linked(k)) for k in sorted(projects)}, []
    for _ in range(EACH):
        for key,bucket in buckets.items():
            row = next((r for r in bucket if fits(r,seen)),None)
            check.require(row is not None,f"too few eligible functions in {key}")
            rows.append(row)
    return sorted(rows,key=rank)


def images(shard):
    """Rebuild only the images of one shard and compare each with the manifest."""
    i, n = map(int,shard.split("/"))
    rows = [json.loads(x) for x in MANIFEST.read_text().splitlines()][i-1::n]
    projects = json.loads(CHOICE.read_text())["chosen"]
    for key in sorted({r["project"] for r in rows}):
        build.fetch(key,projects)
        build.compile_lib(key,sources)
        build.link(key,only={r["symbol"] for r in rows if r["project"] == key})
    wrong = []
    for r in rows:
        path = build.OUT/r["project"]/"images"/(r["symbol"]+".elf")
        if not path.exists() or hashlib.sha256(path.read_bytes()).hexdigest() != r["sha256"]: wrong.append(r["project"]+"/"+r["symbol"])
    check.require(not wrong,f"{len(wrong)} images differ from r2.jsonl: "+", ".join(wrong[:8]))
    print(f"{len(rows)} images match r2.jsonl")


def main():
    p = argparse.ArgumentParser(description=__doc__,formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--choose",action="store_true",help="try the candidates in hash order and compare with r2-projects.json")
    p.add_argument("--write",action="store_true",help="create the project list and the manifest, refusing to overwrite")
    p.add_argument("--sample-only",action="store_true",help="reuse images that are already linked")
    p.add_argument("--images",action="store_true",help="build only the sampled images and check their hashes")
    p.add_argument("--shard",default="1/1",metavar="I/N")
    a = p.parse_args()
    if a.images:
        images(a.shard)
        return
    if a.choose:
        text = json.dumps(choose(),indent=2)+"\n"
        if a.write:
            with CHOICE.open("x") as f: f.write(text)
        check.require(CHOICE.read_text() == text,"project choice drift")
    elif not a.sample_only:
        projects = json.loads(CHOICE.read_text())["chosen"]
        for key in projects:
            build.fetch(key,projects)
            build.compile_lib(key,sources)
            build.link(key)
    data = "".join(json.dumps(r,sort_keys=True,separators=(",",":"))+"\n" for r in sample())
    if a.write:
        with MANIFEST.open("x") as f: f.write(data)
    check.require(MANIFEST.read_text() == data,"r2 sample drift")
    print(sha(data))


if __name__ == "__main__":
    main()
