"""Compare every accepted 16-bit decoding with LLVM's RV32 disassembler.

LLVM prints aliases. Normalize them to the same operand order as the machine
model. Reserved encodings, hints, traps and unsupported extensions may be
rejected by the Lean model even when LLVM emits disassembly.
"""
from collections import Counter
import ctypes as C
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
REGS = ("zero ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 "
        "s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6").split()


def disassembler():
    lib = C.CDLL("libLLVM-19.so")
    for component in ("TargetInfo", "Target", "TargetMC", "Disassembler", "AsmPrinter"):
        init = getattr(lib, "LLVMInitializeRISCV" + component)
        init.restype = None
        init()
    create = lib.LLVMCreateDisasmCPUFeatures
    create.argtypes = [C.c_char_p]*3 + [C.c_void_p, C.c_int, C.c_void_p, C.c_void_p]
    create.restype = C.c_void_p
    ctx = create(b"riscv32-unknown-elf", b"generic-rv32", b"+c,+m", None, 0, None, None)
    if not ctx:
        raise RuntimeError("LLVM did not initialize its RV32 disassembler")
    dis = lib.LLVMDisasmInstruction
    dis.argtypes = [C.c_void_p, C.c_char_p, C.c_uint64, C.c_uint64, C.c_char_p, C.c_size_t]
    dis.restype = C.c_size_t
    lib.LLVMDisasmDispose.argtypes = [C.c_void_p]
    lib.LLVMDisasmDispose.restype = None
    buf = C.create_string_buffer(160)
    try:
        for word in range(65536):
            if word % 4 == 3:
                continue  # Prefix for a longer instruction.
            size = dis(ctx, word.to_bytes(2, "little"), 2, 0, buf, len(buf))
            yield word, buf.value.decode().strip() if size == 2 else "illegal"
    finally:
        lib.LLVMDisasmDispose(ctx)


def expand(text):
    op, *args = re.findall(r"[-.\w]+", text)
    nums = [REGS.index(arg) if arg in REGS else int(arg, 0) for arg in args]
    match op:
        case "ret": return ("jalr", 0, 1, 0)
        case "jr" | "jalr": return ("jalr", int(op == "jalr"), nums[0], 0)
        case "j" | "jal": return ("jal", int(op == "jal"), nums[0])
        case "beqz" | "bnez": return (op[:-1], nums[0], 0, nums[1])
        case "li": return ("addi", nums[0], 0, nums[1])
        case "mv": return ("add", nums[0], 0, nums[1])
        case "nop": return ("addi", 0, 0, 0)
        case "lw": return (op, nums[0], nums[2], nums[1])
        case "sw": return (op, nums[2], nums[0], nums[1])
        case _: return (op, *nums)


def main():
    count = Counter()
    # Keep arguments comfortably below platform command line limits.
    table = list(disassembler())
    for start in range(0, len(table), 8192):
        batch = table[start:start+8192]
        result = subprocess.check_output(
            ["lake", "env", "lean", "--run", "tools/DecodeC.lean", *(str(w) for w, _ in batch)],
            cwd=ROOT, text=True,
        ).splitlines()
        for (word, text), decoded in zip(batch, result, strict=True):
            if decoded == "illegal":
                count["rejected"] += 1
                continue
            op, *args = decoded.removeprefix("Machine.RiscV.Instr.").split()
            actual = (op, *(int(a.strip("()")) for a in args))
            if actual != expand(text):
                raise AssertionError(f"0x{word:04x} decoded as {actual}, LLVM reported {text!r}")
            count["matched"] += 1
    # Prevent a decoder that rejects all words from passing this comparison.
    if count != {"matched": 28460, "rejected": 20692}:
        raise AssertionError(f"Review changed RV32C coverage: {count}")
    print(f"RV32C against LLVM 19: {dict(count)}")


if __name__ == "__main__":
    main()
