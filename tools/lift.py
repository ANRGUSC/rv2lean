#!/usr/bin/env python3
"""Untrusted producer. Kernel checks the emitted transformers against the image."""
import argparse
from dataclasses import dataclass
import hashlib
import io
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from elftools.elf.elffile import ELFFile
from elftools.common.exceptions import ELFError

prepared = globals().get("prepared")
ROOT = Path(__file__).resolve().parents[1]
BRANCH = {"beq": "=", "bne": "≠", "blt": "<", "bge": "≥", "bltu": "<", "bgeu": "≥"}
BINARY = {"add": "+", "mul": "*", "xor": "^^^", "or": "|||", "and": "&&&"}
IMMS = {"xori": "^^^", "ori": "|||", "andi": "&&&"}
LOAD = {"lb": 1, "lbu": 1, "lh": 2, "lhu": 2, "lw": 4}
STORE = {"sb": 1, "sh": 2, "sw": 4}


def require(ok, why):
    if not ok:
        raise ValueError(why)


def extract(raw, *, compressed=False):
    """Small static image profile. Ignore symbols and section naming completely."""
    f = ELFFile(io.BytesIO(raw))
    require(f.elfclass == 32 and f.little_endian, "need little-endian ELF32")
    require(f["e_machine"] == "EM_RISCV" and f["e_type"] == "ET_EXEC", "need RISC-V ET_EXEC")
    require(f["e_flags"] == int(compressed), "ELF flags do not match selected ISA and soft-float ILP32")
    align_pc = 2 if compressed else 4
    headers = list(f.iter_segments())
    require(all(p["p_type"] in {"PT_LOAD", "PT_GNU_STACK", "PT_RISCV_ATTRIBUTES", "PT_NULL"}
                for p in headers), "unexpected program header")
    segments = [p for p in headers if p["p_type"] == "PT_LOAD"]
    require(len(segments) == 1, "require one load segment")
    p = segments[0]
    base, size, offset = p["p_vaddr"], p["p_filesz"], p["p_offset"]
    require(p["p_flags"] == 5 and p["p_memsz"] == size and p["p_paddr"] == base,
            "require immutable RX image without zero fill and matching physical address")
    require(0 < size <= 4096 and size % align_pc == 0 and base % align_pc == 0 and base > 0
            and base + size <= 2**32, "invalid image size, alignment or address range")
    align = p["p_align"]
    require(align in (0, 1) or (align & (align-1) == 0 and (base-offset) % align == 0),
            "bad segment alignment")
    require(offset + size <= len(raw), "truncated instruction bytes")
    entry = f["e_entry"]
    require(base <= entry < base+size and entry % align_pc == 0, "bad entry point")
    for section in f.iter_sections():
        require(section["sh_type"] not in ("SHT_REL", "SHT_RELA", "SHT_RELR"),
                "relocations are unsupported")
    return base, entry, offset, raw[offset:offset+size]


@dataclass(frozen=True)
class Insn:
    op: str
    args: tuple

    def pretty(self):
        return self.op + " " + ", ".join(map(str, self.args))


def decode_words(words, driver):
    """Share the Lean decoder and bound command-line size on large images."""
    if prepared and driver=="tools/Decode.lean":
        from fast import decode as hint
        for w in words:
            result = hint(int(w))
            yield Insn(*result) if result else None
        return
    for i in range(0,len(words),8192):
        batch = words[i:i+8192]
        lines = subprocess.check_output(["lake", "env", "lean", "--run", driver, *batch],
                                        cwd=ROOT, text=True).splitlines()
        require(len(lines)==len(batch), "unexpected decoder output")
        for line in lines:
            if not line.startswith("Machine.RiscV.Instr."):
                yield None
                continue
            op, *params = line.split(".")[-1].split()
            yield Insn(op,tuple(int(p.strip("()")) for p in params))


def decode(code, base, offsets=None, external=(), indirect=None, refused=(), callbacks=()):
    indirect = indirect or {}
    driver = "tools/DecodeC.lean" if offsets is not None else "tools/Decode.lean"
    if offsets is None:
        offsets = list(range(0, len(code), 4))
    words = [str(int.from_bytes(code[i:j], "little")) for i,j in zip(offsets, offsets[1:] + [len(code)])]
    boundaries = set(offsets)
    insns = []
    for i, ins in enumerate(decode_words(words,driver)):
        at = f"at 0x{base+offsets[i]:08x}"
        require(ins is not None, f"illegal or unsupported instruction {at}")
        op, args = ins.op, ins.args
        require(op not in ("ecall", "ebreak", "fence"), f"unsupported {op} {at}")
        pc = base+offsets[i]
        if pc in callbacks or pc in indirect:
            require(op == "jalr" and args != (0,1,0) and args[0] in (0,1)
                    and (args[0] == 0 or i+1 < len(words)), f"invalid indirect site {at}")
            if pc in indirect:
                require(indirect[pc] and all(t-base in boundaries for t in indirect[pc]),
                        f"invalid indirect target {at}")
            insns.append(Insn(op,args))
            continue
        if pc in refused:
            require(op in ("jal","jalr"), f"invalid refusal site {at}")
            insns.append(Insn(op,args))
            continue
        if op == "jalr" and args != (0,1,0):
            require(i > 0 and args[:2] == (1,1) and insns[-1].op=="auipc"
                    and insns[-1].args[0]==1, f"unsupported indirect transfer {at}")
            dest = (base+offsets[i-1]+insns[-1].args[1]*4096+args[2]) & 0xfffffffe
            require((dest-base in boundaries or dest in external) and i+1<len(words), f"invalid call target {at}")
        if op in BRANCH or op == "jal":
            dest = offsets[i] + args[-1]
            require(dest in boundaries, f"invalid target {at}")
        if op not in ("jal", "jalr"):
            require(i+1 < len(words), f"fall-through past image {at}")
        insns.append(Insn(op, args))
    targets = {offsets[j]+i.args[-1] for j,i in enumerate(insns) if i.op in BRANCH or i.op=="jal"}
    accounted = set(indirect) | set(refused) | set(callbacks)
    for j,i in enumerate(insns):
        if i.op=="jalr" and i.args!=(0,1,0) and base+offsets[j] not in accounted:
            require(offsets[j] not in targets, "transfer splits AUIPC/JALR call")
    require(callbacks or any(i.op=="jalr" and i.args==(0,1,0) for i in insns), "no return instruction")
    return insns


def lit(n):
    return str(n) if n >= 0 else f"({n})"


def cond(ins, reg):
    a, b, _ = ins.args
    sign = "signed32 " if ins.op in ("blt", "bge") else ""
    return f"{sign}{reg(a)} {BRANCH[ins.op]} {sign}{reg(b)}"


def alu(ins, reg, pc=None):
    op = ins.op
    if op in ("lui","auipc"):
        _, immediate = ins.args
        return (f"{pc} + " if op=="auipc" else "") + f"{immediate} * 4096"
    d, a, b = ins.args
    x = reg(a)
    if op == "addi":
        return f"addImm {x} {lit(b)}"
    if op in IMMS:
        return f"{x} {IMMS[op]} unsigned {lit(b)}"
    if op == "slti":
        return f"if signed32 {x} < {lit(b)} then 1 else 0"
    if op == "sltiu":
        return f"if {x} < unsigned {lit(b)} then 1 else 0"
    if op in ("slli", "srli", "srai", "sll", "srl", "sra"):
        n = str(b) if op.endswith("i") else f"({reg(b)} % 32)"
        if op.startswith("sra"):
            return f"unsigned (signed32 {x} / 2^{n})"
        return f"{x} {'*' if op.startswith('sll') else '/'} 2^{n}"
    y = reg(b)
    if op in BINARY:
        return f"{x} {BINARY[op]} {y}"
    if op == "sub":
        return f"{x} + modulus - {y}"
    if op == "slt":
        return f"if signed32 {x} < signed32 {y} then 1 else 0"
    if op == "sltu":
        return f"if {x} < {y} then 1 else 0"
    if op == "mulhu":
        return f"({x} * {y}) / 2^32"
    if op in ("mulh", "mulhsu"):
        sign = "signed32" if op == "mulh" else "Int.ofNat"
        return f"unsigned ((signed32 {x} * {sign} {y}) / 2^32)"
    if op in ("div","rem"):
        zero = "(modulus-1)" if op=="div" else x
        fn = "tdiv" if op=="div" else "tmod"
        return f"if {y} = 0 then {zero} else unsigned (Int.{fn} (signed32 {x}) (signed32 {y}))"
    if op in ("divu", "remu"):
        return (f"if {y} = 0 then modulus-1 else {x} / {y}" if op == "divu"
                else f"if {y} = 0 then {x} else {x} % {y}")
    raise ValueError(f"unsupported ALU operation {op}")


def action(ins):
    op, a = ins.op, ins.args
    reg = lambda r: f"(read s {r})"
    if op in BRANCH:
        return f"some (if {cond(ins, reg)} then branchOrTrap s {lit(a[2])} else next s)"
    if op == "jal":
        return f"jump s {a[0]} (unsigned (Int.ofNat s.pc + {lit(a[1])}))"
    if op == "jalr":
        return f"jump s {a[0]} (addr s {a[1]} {lit(a[2])} &&& 0xfffffffe)"
    if op in ("lui", "auipc"):
        extra = "s.pc + " if op == "auipc" else ""
        return f"setReg s {a[0]} ({extra}{a[1]} * 4096)"
    d, r, b = a
    if op in LOAD:
        value = {"lb": "(unsigned (sext 8 v))", "lh": "(unsigned (sext 16 v))"}.get(op, "v")
        return f"loadResult s (addr s {r} {lit(b)}) {LOAD[op]} (fun v => next (write s {d} {value}))"
    if op in STORE:
        return f"storeResult s (addr s {d} {lit(b)}) {STORE[op]} (read s {r})"
    if op in ("div", "rem"):
        zero = "(modulus-1)" if op == "div" else reg(r)
        fn = "tdiv" if op == "div" else "tmod"
        return (f"if {reg(b)} = 0 then setReg s {d} {zero} else "
                f"setReg s {d} (unsigned (Int.{fn} (signed32 {reg(r)}) (signed32 {reg(b)})))")
    return f"setReg s {d} ({alu(ins, reg)})"


def finish_module(name, body, expr):
    if "theorem structured_sound" in expr or "def contract " in expr:
        body = body.replace("import RV2Lean.Rules", "import RV2Lean.Layout")
    return body + expr + f"end {name}\n"


def generate(raw, name, state_only=False, require_scalar=False, *, report=None, selection=None, uart=False, auto=False):
    # Preserve the original JSON string for singleton targets.
    indirect = {int(k,0): tuple(int(x,0) for x in ([v] if isinstance(v,str) else v))
                for k,v in (report or {}).get("indirect",{}).items()}
    explore = report is not None and "refused" in report
    refused = {int(k,0):v for k,v in report["refused"].items()} if explore else ()
    export = bool((report or {}).get("export_contract"))
    linked = bool((report or {}).get("open_calls"))
    callbacks = set()
    if linked:
        callbacks = {pc for pc,reason in refused.items() if reason == "unresolved JALR"}
        require(callbacks, "no unresolved JALR for --open-calls")
        if report.get("sparse"):
            report["external_sites"] = sorted(callbacks)
        for pc in callbacks:
            del refused[pc]
            del report["refused"][hex(pc)]
    def decoder(code,base,offsets=None):
        return decode(code,base,offsets,external=(0x40000068,) if uart else (),indirect=indirect,refused=refused,callbacks=callbacks)
    def analyze(program, start, base, offsets):
        from cfg import CFG
        require(program[start].op!="jalr" or program[start].args==(0,1,0) or base+offsets[start] in indirect or base+offsets[start] in callbacks,
                "entry splits AUIPC/JALR call")
        graph=CFG(program,[base+o for o in offsets],start,indirect,refused,callbacks)
        if report is not None: report.update(graph.report())
        return graph
    require(re.fullmatch("[A-Z][A-Za-z0-9_]*", name), "use a capitalized Lean namespace")
    if len(raw) >= 40 and int.from_bytes(raw[36:40], "little") == 1:
        from compressed import generate as generate_c
        from scalar import scalar_layer
        image = selection or extract(raw, compressed=True)
        def recover(program, start, offsets, widths):
            graph = analyze(program,start,image[0],offsets)
            if state_only:
                return ""
            from flow import extract as flow
            return (scalar_layer(program, start, image[0], alu, cond, lit, BRANCH, offsets, widths)
                    or flow(graph, widths, True, alu, cond, lit, report))
        body, expr = generate_c(raw, name, image, decoder, action, lit, cond, BRANCH, recover, require)
        require("theorem scalar_correct" in expr or not require_scalar, "function does not fit the scalar extraction profile")
        return finish_module(name, body, expr)
    base, entry, offset, code = selection or extract(raw)
    if (report or {}).get("sparse"):
        from sparse import generate_sparse
        return generate_sparse(raw,name,selection,report,indirect,refused,decode_words,action,alu,cond,lit)
    program = decoder(code, base)
    graph = analyze(program,(entry-base)//4,base,range(0,len(code),4))
    if explore and not linked:
        from probe import proposals
        focus = report.get("focus",False)
        plans = proposals(graph, report, report.pop("search_steps",512), record=focus)
        if focus and plans:
            # The focused transformer refuses every unvisited instruction.
            # The whole-state function and the exact decoded image are unchanged.
            from cfg import CFG
            keep = set(plans[0].pop("visited"))
            plans = [plans[0]]
            refused.update({a:"outside explored path" for a in graph.pc if a not in keep and a not in refused})
            graph = CFG(program,graph.pc,graph.entry,indirect,refused)
        report["proposals"] = plans
    cells = [", ".join(f"0x{b:02x}" for b in code[i:i+4]) for i in range(0, len(code), 4)]
    text = ",\n    ".join(f"({cell})" for cell in cells)
    lines = ",\n    ".join(f"/- {base+4*i:08x} {op.pretty()} -/ fun s => {action(op)}"
                          for i, op in enumerate(program))
    ops = ", ".join(f".{i.op} " + " ".join(map(lit, i.args)) for i in program)
    body = f'''-- Generated by RV2Lean. The theorem concerns the RX bytes below.
-- ELF SHA-256 {hashlib.sha256(raw).hexdigest()}  file offset {offset}
import RV2Lean.Rules

open Machine.RiscV RV2Lean
namespace {name}
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def image : Image where
  base := 0x{base:08x}
  entry := 0x{entry:08x}
  text := [
    {text} ]

def blocks : Plan := [
    {lines} ]

theorem checked : Valid image blocks := by
  apply validate [{ops}]
  · decide +kernel
  · rfl

def lifted (stop fuel : Nat) (s : State) : Outcome :=
  drive (dispatch image.base blocks) stop fuel s

theorem correspondence (stop fuel : Nat) (s : State) :
    drive (machine image) stop fuel s = lifted stop fuel s := by
  rw [specialize checked]
  rfl

theorem terminates {{stop fuel : Nat}} {{s t : State}}
    (h : lifted stop fuel s = .returned t) : Returns image stop s t :=
  returns_of_drive ((correspondence stop fuel s).trans h)

'''
    from scalar import scalar_layer
    expr = "" if state_only or indirect or explore or export or (report or {}).get("witnessed") else scalar_layer(program, (entry-base)//4, base, alu, cond, lit, BRANCH)
    if auto and not require_scalar and expr:
        # Sharing the structured fragments avoids reducing long
        # chains of masked symbolic arithmetic in a single kernel equality.
        if (("theorem read_correct" in expr and
             (len(program) > 6 or any(i.op in ("slli","srli","srai","mul") for i in program)))
                or ("theorem scalar_correct" in expr and not graph.feedback and len(program) > 16)):
            expr = ""
    if not expr and not state_only:
        from flow import extract as flow
        expr = flow(graph, [4]*len(program), False, alu, cond, lit, report, auto, export)
    require("theorem scalar_correct" in expr or not require_scalar, "function does not fit the scalar extraction profile")
    result = finish_module(name, body, expr)
    if explore:
        result = result.replace("import RV2Lean.Layout", "import RV2Lean.Explore")
    elif auto:
        result = result.replace("import RV2Lean.Layout", "import RV2Lean.Inputs")
    return result


def layout_contract(layout, code, name):
    """Specialize the generic checker to a caller-supplied public memory layout."""
    require("def layoutCheck :" in code, "--layout requires a structured function with a layout checker")
    require(isinstance(layout, dict) and {"size", "sp", "args"} <= layout.keys()
            <= {"size", "sp", "args", "words"}, "expected layout size, sp, args and optional words")
    size, sp, args = layout["size"], layout["sp"], layout["args"]
    words = layout.get("words", [])
    word = lambda n: type(n) is int and 0 <= n < 2**32
    require(type(size) is int and 0 <= size <= 2**32 and word(sp), "invalid RAM size or stack pointer")
    require(isinstance(args, list) and len(args) <= 8 and all(map(word, args)), "invalid argument registers")
    require(isinstance(words, list) and all(isinstance(pair, list) and len(pair) == 2
            and all(map(word, pair)) and pair[0]+4 <= size for pair in words), "invalid descriptor words")
    addresses = sorted(p for p, _ in words)
    require(all(p+4 <= q for p, q in zip(addresses, addresses[1:])), "overlapping descriptor words")
    machine = "C.machine" if "def image : C.Image" in code else "machine"
    end = f"end {name}\n"
    return code.removesuffix(end) + f"""
def certifiedLayout : Flow.Layout := ⟨{size}, {sp}, {args}, {list(map(tuple, words))}⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem accepted : accepts certifiedLayout = true := by decide +kernel

def transform (v : Flow.Values) (h : certifiedLayout.Entry v) :=
  summary certifiedLayout accepted v h

theorem transform_correct (v : Flow.Values) (h : certifiedLayout.Entry v) :
    Total ({machine} image) (v.atPC image.entry)
      ((transform v h).get 10) (transform v h).ram (transform v h).log :=
  summary_correct certifiedLayout accepted v h

theorem transform_frame (v : Flow.Values) (h : certifiedLayout.Entry v)
    (i : Nat) (sep : Flow.Layout.Outside (layoutCheck.writes certifiedLayout) i) :
    (transform v h).ram[i]? = v.ram[i]? :=
  layoutCheck.result_frame accepted v h i sep

""" + end


def main():
    if sys.argv[1:2] in (["doctor"], ["scan"], ["verify"]):
        from adoption import run
        sys.exit(run(sys.argv[1:]))
    parser = argparse.ArgumentParser(description=__doc__, epilog=(
        "Also available: rv2lean doctor [--prepare], rv2lean scan ELF, "
        "rv2lean verify ELF --symbol NAME --contract EXPR. See each command's --help."))
    parser.add_argument("elf", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--name", help="Lean namespace (default: output stem)")
    target = parser.add_mutually_exclusive_group()
    target.add_argument("--symbol", help="select a sized STT_FUNC from a static firmware ELF")
    target.add_argument("--address", type=lambda n:int(n,0), help="function virtual address")
    parser.add_argument("--size", type=lambda n:int(n,0), help="code bytes for a stripped ELF")
    parser.add_argument("--include",action="append",default=[],help="also decode the contiguous span through this callee")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--state-only", action="store_true", help="only emit the checked whole-state transformer")
    group.add_argument("--require-scalar", action="store_true", help="fail unless a total scalar expression is certified")
    group.add_argument("--require-summary", action="store_true",
                       help="require a total functional certificate, excluding guarded functions")
    parser.add_argument("--focus", action="store_true",
                        help="limit the structured graph to instructions on the preferred --explore probe")
    parser.add_argument("--search-steps", type=int, metavar="N",
                        help="limit each untrusted --explore probe to N steps (default 512)")
    parser.add_argument("--export-contract", action="store_true",
                        help="export a reusable Lean contract for a closed RV32IM helper with --auto")
    parser.add_argument("--open-calls", action="store_true",
                        help="prove a conditional summary over caller-supplied callback contracts with --auto")
    parser.add_argument("--witnessed",action="store_true",
                        help="require kernel-checked nonempty domains and a memory frame (automatic RV32IM)")
    parser.add_argument("--every-caller", action="store_true",
                        help="also prove, and require, that the function returns to every aligned caller address")
    parser.add_argument("--adaptive", action="store_true",
                        help="try automatic RV32IM total summaries with increasing budgets (POSIX)")
    parser.add_argument("--wide",type=Path,metavar="FILE",
                        help="with --adaptive, also join the result with proofs from sampled runs in a second module")
    parser.add_argument("--prior-report",type=Path,
                        help="try a prior adaptive winner first on the same ELF, always rechecking Lean")
    parser.add_argument("--adaptive-seconds", type=int,
                        help="cap cumulative subprocess wall time across --adaptive attempts")
    parser.add_argument("--require-unblocked", action="store_true",
                        help="decline sparse proofs with an explicit refusal")
    parser.add_argument("--rescue",choices=["repair","regions","smt","joint","stack","fields","deep","wide","callee","latch"],help="late witness search with --refine")
    parser.add_argument("--extended-check", action="store_true",help="retry with larger Lean limits (fields retains normal limits)")
    parser.add_argument("--no-z3",action="store_true",help="disable optional solver retries with --adaptive")
    parser.add_argument("--refine", action="store_true",
                        help="try comparison and pointer repairs with --expanded --focus")
    parser.add_argument("--expanded", action="store_true",
                        help="raise RV32IM sparse graph, search and Lean budgets")
    parser.add_argument("--sparse", action="store_true",
                        help="use original PCs for disjoint RV32IM paths, requires --auto --require-summary")
    parser.add_argument("--explore", action="store_true",
                        help="search for witnessed RV32IM domains and explicitly refuse unresolved paths")
    parser.add_argument("--auto", action="store_true", help="discover direct RV32IM callees and infer input conditions")
    parser.add_argument("--target", action="append", default=[], metavar="PC=SYMBOL",
                        help="allow this checked helper at a JALR site in --auto mode (repeat for alternatives)")
    parser.add_argument("--layout", type=Path, help="prove a total structured summary for public layout JSON")
    parser.add_argument("--report", type=Path, help="write CFG, natural loops, calls and certificate kind as JSON")
    parser.add_argument("--check", action="store_true", help="verify an existing generated file without changing it")
    parser.add_argument("--esp32-c3", action="store_true",
                        help="also require the segment to fit ESP32-C3 IROM or IRAM")
    parser.add_argument("--idf-app", type=Path,
                        help="verify a selected ESP32-C3 function against a matching ESP-IDF app.bin")
    parser.add_argument("--reached", action="store_true",
                        help="import only the RV32IMC code an entry can reach, indirect transfers included (--state-only)")
    parser.add_argument("--uart-rom", action="store_true",
                        help="allow the C3 UART ROM call as an explicit external exit")
    args = parser.parse_args()
    require(not args.witnessed or args.adaptive or
            (args.auto and args.require_summary and not (args.open_calls or args.layout or args.export_contract)),
            "--witnessed needs --adaptive or --auto --require-summary")
    require(not args.every_caller or not (args.state_only or args.open_calls or args.export_contract or
                                          args.layout or args.uart_rom),
            "--every-caller needs a total result and cannot be combined with --layout or conditional modes")
    require(args.adaptive_seconds is None or (args.adaptive and args.adaptive_seconds>0),
            "--adaptive-seconds needs --adaptive and a positive number of seconds")
    require(not args.prior_report or args.adaptive, "--prior-report needs --adaptive")
    require(not args.wide or (args.adaptive and args.witnessed), "--wide needs --adaptive --witnessed")
    require(not args.require_unblocked or args.sparse or args.explore,
            "--require-unblocked needs --sparse or --explore")
    require(not args.extended_check or args.refine,"--extended-check needs --refine")
    require(not args.rescue or args.refine,"--rescue requires --refine")
    require(not args.no_z3 or args.adaptive or args.rescue in ("latch","callee","wide"),
            "--no-z3 requires --adaptive or a rank search")
    require(not args.refine or (args.expanded and args.focus), "--refine needs --expanded --focus")
    if args.adaptive:
        require((args.symbol or args.address is not None) and
                not (args.state_only or args.require_scalar or args.include or args.focus or
                     args.search_steps is not None or args.layout or args.open_calls or args.export_contract
                     or args.sparse or args.explore or args.expanded or args.idf_app or args.esp32_c3 or args.uart_rom),
                "--adaptive needs --symbol or --address and controls its own automatic summary flags")
        require(re.fullmatch("[A-Z][A-Za-z0-9_]*",args.name or args.output.stem),
                "use a capitalized Lean namespace")
        from budget import adaptive
        from fast import prepare,session
        token = session.set(prepare(ROOT))
        try:
            return adaptive(args)
        finally:
            session.reset(token)
    if args.expanded:
        require(args.sparse,"--expanded requires --sparse")
        if args.search_steps is None and not args.open_calls:
            args.search_steps = 262144 if args.rescue == "wide" else 65536
    if args.sparse:
        require(args.auto and (args.require_summary or (args.open_calls and args.expanded)) and not (args.export_contract or args.idf_app),
                "--sparse needs --auto and either --require-summary or --expanded --open-calls without export or IDF images")
        args.explore = True
    if args.reached:
        require(args.state_only and (args.symbol or args.address is not None) and
                not (args.auto or args.include or args.esp32_c3 or args.idf_app or args.uart_rom or args.layout),
                "--reached needs --state-only and --symbol or --address, without --auto, --include, --layout or C3 options")
    if args.export_contract:
        require(args.auto and not (args.open_calls or args.explore or args.layout or args.require_summary
                                   or args.state_only or args.require_scalar),
                "--export-contract requires --auto and a closed helper")
    if args.open_calls:
        require(not (args.require_summary or args.focus or args.search_steps is not None),
                "--open-calls is conditional and incompatible with --require-summary, --focus or --search-steps")
        args.explore = True
    require(not args.explore or (args.auto and not (args.require_scalar or args.state_only or args.layout)),
            "--explore requires --auto without --layout, --require-scalar or --state-only")
    require(not args.target or args.auto, "--target requires --auto")
    if args.idf_app:
        require(args.esp32_c3 and (args.symbol or args.address is not None),
                "--idf-app requires --esp32-c3 and a symbol or address")
        require(args.output.resolve()!=args.idf_app.resolve() and
                (not args.report or args.report.resolve()!=args.idf_app.resolve()),
                "cannot overwrite IDF application")
    output = args.output.resolve()
    require(output.suffix == ".lean", "output must have extension .lean")
    byte_mode = args.rescue in ("deep","wide","callee","latch")
    target = ("RV2Lean.Counted" if args.expanded else "RV2Lean.Bytes" if byte_mode
              else "RV2Lean.Sparse" if args.sparse
              else "RV2Lean.Reached" if args.reached
              else "RV2Lean.Explore" if args.explore else "RV2Lean.Fields" if args.auto else "RV2Lean.Layout")
    if not prepared:
        # A reached-code file also imports the rules, which RV2Lean.Reached does not.
        targets = [target, "RV2Lean.Rules"] if args.reached else [target]
        subprocess.run(["lake", "build", *targets], cwd=ROOT, check=True, stdout=sys.stderr)
    raw = args.elf.read_bytes()
    report = dict(sha256=hashlib.sha256(raw).hexdigest())
    if args.witnessed:
        require(raw[36:40]==bytes(4),"--witnessed requires RV32IM")
        report["witnessed"] = True
    if args.sparse:
        report["sparse"] = True
        if args.expanded:
            report["expanded"] = True
            if args.refine:
                report["refine"] = True
                if args.extended_check and args.rescue!="fields":
                    report["extended_check"] = True
                if args.rescue:
                    report["rescue"] = args.rescue
                    if byte_mode:
                        report["bytes_mode"] = True
                        if args.rescue in ("latch","callee","wide") and not args.no_z3:
                            report["rank_solver"] = True
    if args.export_contract:
        report["export_contract"] = True
    if args.open_calls:
        report["open_calls"] = True
    if args.focus:
        require(args.explore, "--focus requires --explore")
        report["focus"] = True
    if args.search_steps is not None:
        require(args.explore and 1 <= args.search_steps <= (262144 if args.rescue == "wide" else 65536), "--search-steps needs --explore and 1..65536")
        report["search_steps"] = args.search_steps
    selection, data = None, ""
    if args.symbol or args.address is not None:
        from firmware import select
        if prepared:
            from fast import selection as reuse
            selection,data=reuse(raw,args,report,prepared[1],select)
        else:
            selection,data=select(raw,args,report)
    else:
        require(not args.auto and not args.include and args.size is None, "use --symbol or --address for selection")
    if args.esp32_c3:
        base, _, _, text = selection or extract(raw, compressed=raw[36:40] == bytes([1, 0, 0, 0]))
        require(any(lo <= base and base+len(text) <= hi for lo, hi in
                    [(0x42000000, 0x42800000), (0x4037c000, 0x403e0000)]),
                "image is outside ESP32-C3 IROM/IRAM")
    if args.uart_rom:
        require(args.esp32_c3 and selection and args.state_only and raw[36:40]==bytes([1,0,0,0]),
                "--uart-rom needs --esp32-c3 --state-only and an RV32IMC selection")
    if prepared:
        report["_prepared"] = True
    if args.reached:
        from reached import generate_reached
        name = args.name or output.stem
        require(re.fullmatch("[A-Z][A-Za-z0-9_]*", name), "use a capitalized Lean namespace")
        code = generate_reached(raw, name, selection, report, decode_words, lit)
    else:
        code = generate(raw, args.name or output.stem, args.state_only, args.require_scalar,
                        report=report, selection=selection, uart=args.uart_rom, auto=args.auto)
    report.pop("_prepared",None)
    if args.require_unblocked:
        require(not report.get("flow",{}).get("blocked"),"candidate still has explicit refusals")
    if args.export_contract:
        require("def contract " in code, "could not construct a closed helper contract")
    if args.open_calls:
        require(report.get("flow",{}).get("callbacks"), "no reachable callback contract generated")
    if args.explore and "def layoutCheck :" not in code:
        report.pop("proposals",None)
    if data:
        anchor = "def entry :" if args.reached else "def image :"
        code=code.replace(anchor,data+anchor,1)
    if args.layout:
        require(args.layout.resolve() != output and (not args.report or args.layout.resolve() != args.report.resolve()),
                "cannot overwrite layout")
        report["layout"] = json.loads(args.layout.read_text())
        code = layout_contract(report["layout"], code, args.name or output.stem)
    layer = ("total layout" if args.layout else
             "total scalar" if "theorem scalar_correct" in code else
             "total read-only" if "theorem read_correct" in code else
             "total array" if "theorem array_correct" in code else
             "total transform" if "theorem transform_correct" in code else
             "total call" if "theorem call_correct" in code else "")
    if not layer and not args.sparse:
        from return_rules import append_rules
        code=append_rules(code,args.name or output.stem)
    output.parent.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(dir=os.environ.get("RV2LEAN_SCRATCH",ROOT)) as tmp:
        candidate = Path(tmp)/"Candidate.lean"
        cmd = ([prepared[0]] if prepared else ["lake","env","lean"]) + [
            "-DwarningAsError=true",str(candidate)]
        verified = False
        if args.auto and not args.open_calls and not layer and "def layoutCheck :" in code:
            from inputs import with_inputs, with_fields, field_candidates
            name = args.name or output.stem
            if args.explore:
                from inputs import explored
                plans = report.pop("proposals")
                report["probes_returning"] = len(plans)
                # Avoid retries on duplicate proposals. Include an alternate
                # set of reads when the first path could not be certified.
                attempts, seen = [], set()
                for plan in plans:
                    key = (tuple(plan["fields"]),plan["fill"] if plan["fields"] else None,
                           tuple(plan["transfers"]))
                    if args.refine:
                        key += (tuple(plan["args"]),tuple(plan["patches"]))
                    if key in seen:
                        continue
                    seen.add(key)
                    kind = "descriptors" if plan["fields"] else "inputs"
                    proposal = explored(code, name, plan, shared_frame=True)
                    if args.sparse:
                        from sparse import loaded_theorem
                        proposal = loaded_theorem(proposal, name, kind)
                        if args.expanded:
                            proposal = proposal.replace("set_option maxHeartbeats 4000000","set_option maxHeartbeats 40000000")
                            proposal = proposal.replace("set_option maxRecDepth 8192","set_option maxRecDepth 32768")
                    attempts.append((kind, proposal, plan))
                    if len(attempts) == (8 if args.refine else 3):
                        break
            else:
                fields = field_candidates(report)
                attempts = [("inputs", with_inputs(code, name, shared_frame=True), None)]
                if fields:
                    attempts.append(("fields", with_fields(code, name, fields), None))
                    if args.witnessed and any(a["base"] is None for a in
                                              report["analysis_hints"]["memory_accesses"]):
                        # A loaded pointer is often the base of a later access.
                        # Try the observed-field witness before repeating Lean
                        # with a register-only proposal. Both remain available.
                        attempts.reverse()
            # A separate screen costs an entire Lean frontend invocation.
            # For a single short witnessed candidate go straight to the kernel.
            if args.witnessed and len(attempts)==1 and len(attempts[0][1])<48000 and not args.expanded:
                report.pop("_preview",None)
            if "_preview" in report:
                from budget import screen
                attempts = screen(report,attempts,candidate,cmd,prepared[1] if prepared else None)
            shared = None
            large = bool(prepared and args.expanded and any(len(src)>256000 for _,src,_ in attempts))
            if prepared and not large and len(attempts)>1 and report.get("screen")=="inconclusive":
                # Fall back to isolated checks on unexpected diagnostics.
                from fast import retry
                shared = retry(prepared[0],ROOT,attempts,candidate.parent)
                if shared is not None:
                    attempts = attempts[shared:shared+1]
                    report["incremental"] = shared
            checker = None
            for kind, proposal, plan in attempts:
                candidate.write_text(proposal)
                # A failed witness never enters the certificate. Check the
                # original guarded definition if neither proposal succeeds.
                resources = ["-j1", "-M1600"] if args.explore else ["-M1024"]
                if args.expanded:
                    resources = (["-j1","-M7680","-s131072"] if report.get("extended_check") else
                                 ["-j1","-M6144","-s65536"])
                if shared is None:
                    if large and len(proposal)>256000:
                        if checker is None:
                            from parts import PrefixChecker
                            checker = PrefixChecker(cmd[:-1]+resources,ROOT,candidate.parent)
                        trial = checker.check(proposal)
                        report["split_check"] = True
                        report["reused_parts"] = checker.hits
                    else:
                        trial = subprocess.run(cmd[:-1]+resources+[cmd[-1]], cwd=ROOT, capture_output=True, text=True)
                if shared is not None or not trial.returncode:
                    code, layer, verified = proposal, "total " + kind, True
                    if plan:
                        report["witness"] = plan
                        if report["flow"]["blocked"]:
                            layer = "total restricted-" + kind
                    if kind == "fields":
                        report["public_words"] = [dict(register=r, offset=n) for r,n in fields]
                    break
                if args.explore and "is false" not in trial.stdout:
                    report["probe_diagnostic"] = (trial.stdout + trial.stderr).replace(str(candidate), "Candidate.lean")[:600]
                    # A broken base proof or resource failure is different
                    # from an abstract precondition evaluating to false.
                    if args.require_summary:
                        sys.stderr.write(report["probe_diagnostic"] + "\n")
                        trial.check_returncode()
                    break
                report[kind+"_skipped"] = ("witness rejected" if "is false" in trial.stdout
                    else "witness not verified")
        report.pop("_preview",None)
        if args.witnessed:
            require(verified and all("theorem "+n+" " in code for n in
                ("domain_inhabited","transform_correct","transform_frame")),
                "no witnessed, framed total summary")
        require(layer or not args.require_summary, "no total summary for this control flow or memory pattern")
        if args.every_caller:
            from every import certify
            code, premise = certify(code,args.name or output.stem)
            report["every_caller"], verified = premise, True
        if args.check:
            require(output.read_bytes() == code.encode(), "generated file is stale")
        if not verified:
            candidate.write_text(code)
            # Standalone scalar and structured proofs do not go through the
            # witness loop. Bound those as well for automatic total extraction.
            if args.auto and args.require_summary:
                cmd = cmd[:-1]+["-j1","-M1600",cmd[-1]]
            subprocess.run(cmd, cwd=ROOT, check=True)
        if not args.check:
            output.write_text(code)
    if args.export_contract:
        layer = "callee contract"
    if not layer and "theorem structured_sound" in code:
        layer = "conditional callbacks" if args.open_calls else "guarded structured"
    if args.sparse:
        layer += " + sparse state"
    else:
        layer = layer + " + whole state" if layer else "whole state only"
    if args.report:
        report["certificate"]=layer
        require(args.report.resolve() not in (output,args.elf.resolve()),"report must use a separate path")
        args.report.write_text(json.dumps(report,indent=2)+"\n")
    print(f"checked {output} ({layer})")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, ELFError, OSError, subprocess.CalledProcessError) as error:
        sys.exit(f"rv2lean: {error}")
