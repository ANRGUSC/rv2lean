"""Replay a direct edge and check that the next step uses the actual callee window."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile
from types import SimpleNamespace

from firmware import select
from firmware_edge import direct_jump, packet_at, replay, run_lean
from firmware_preflight import preflight


def lean_packet(data):
    return (".half 0x%02x 0x%02x" if len(data) == 2 else
            ".full (0x%02x, 0x%02x, 0x%02x, 0x%02x)") % tuple(data)


def compose_text(edge_source, record, callee_bytes):
    pc = int(record["pc"], 0)
    destination = int(record["destination"], 0)
    result, displacement = direct_jump(bytes.fromhex(record["instruction_hex"]))
    ra = (pc + record["width"]) % (1 << 32)
    return "import RV2Lean.C3Segments\n" + edge_source + f"""
namespace FirmwareHandoffCertificate

def caller : C.Image := ⟨{pc}, {pc}, [FirmwareEdgeCertificate.packet]⟩
def callee : C.Image := ⟨{destination}, {destination}, [{lean_packet(callee_bytes)}]⟩
def windows : List C.Image := [caller, callee]

def handoff (b : C3.Board) : C3.Board :=
  {{b with cpu := {{write b.cpu {result} {ra} with pc := {destination}}}}}

theorem step_caller (b : C3.Board) (pc : b.cpu.pc = {pc})
    (live : b.cpu.halted = false) (clean : b.cpu.trap = none) :
    C3.step caller b .run = some (handoff b) := by
  have ready : (!b.cpu.halted && b.cpu.trap.isNone) = true := by simp [live, clean]
  have range : (caller.base ≤ b.cpu.pc && b.cpu.pc < modulus && b.cpu.pc % 2 == 0) = true := by
    rw [pc]
    decide +kernel
  have decoded : C3.fetch caller.text (b.cpu.pc - caller.base) =
      some ({record["width"]}, .jal {result} ({displacement})) := by
    rw [pc]
    decide +kernel
  rw [C3Segments.step_from_fetch _ _ _ _ ready range decoded]
  have actual := FirmwareEdgeCertificate.selected_instruction_effect b.cpu pc
  rw [FirmwareEdgeCertificate.kernel_selected] at actual
  change (do
    let (w, i) ← C.unpack FirmwareEdgeCertificate.packet
    C.execute w i b.cpu) = _ at actual
  rw [FirmwareEdgeCertificate.independently_decoded] at actual
  change C.execute {record["width"]} (.jal {result} ({displacement})) b.cpu =
    some (handoff b).cpu at actual
  change (C.execute {record["width"]} (.jal {result} ({displacement})) b.cpu).map
    (fun cpu => {{b with cpu := cpu}}) = _
  rw [actual] <;> rfl

theorem next_instruction_is_in_the_linked_callee
    (b : C3.Board) (pc : b.cpu.pc = {pc})
    (live : b.cpu.halted = false) (clean : b.cpu.trap = none) :
    C3Segments.run windows b [.run, .run] = C3.step callee (handoff b) .run := by
  have callerHere : C3Segments.startsAt caller {pc} = true := by decide +kernel
  have calleeNotHere : C3Segments.startsAt callee {pc} = false := by decide +kernel
  have callerNotThere : C3Segments.startsAt caller {destination} = false := by decide +kernel
  have calleeThere : C3Segments.startsAt callee {destination} = true := by decide +kernel
  have before : C3Segments.atPC windows b.cpu.pc = some caller := by
    rw [pc]
    simp [C3Segments.atPC, windows, callerHere, calleeNotHere]
  have after : C3Segments.atPC windows (handoff b).cpu.pc = some callee := by
    change C3Segments.atPC windows {destination} = some callee
    simp [C3Segments.atPC, windows, callerNotThere, calleeThere]
  exact C3Segments.execute_next_window_result windows b (handoff b) caller callee
    before (step_caller b pc live clean) after

end FirmwareHandoffCertificate
"""


def checked_handoff(raw, binary, edge, source, work):
    replay(raw, binary, edge, source, work)
    identity = preflight(raw, binary)
    target = int(edge["destination"], 0)
    site = int(edge["pc"], 0)
    if target == site:
        raise ValueError("source and target window are identical; expected a cross-window transfer")
    image = work / "callee.bin"
    image.write_bytes(binary)
    # A unique sized ELF function at the exact destination is required; a
    # branch into an arbitrary address is not guessed to be a new function.
    args = SimpleNamespace(symbol=None, include=[], esp32_c3=True, idf_app=image,
                           size=None, address=target)
    selected = {}
    (base, _, _, code), _ = select(raw, args, selected)
    first = packet_at(base, code, target)
    text = compose_text(source, edge, first)
    run_lean(text, work)
    return text, {"status": "checked_two_instruction_cross_window_handoff",
                  "application_guarantees_closed": 0,
                  "elf_sha256": identity["elf_sha256"], "app_sha256": identity["app_sha256"],
                  "source_edge_sha256": edge["lean_sha256"], "handoff_lean_sha256": sha256(text.encode()).hexdigest(),
                  "caller": edge["pc"], "callee": edge["destination"],
                  "callee_first_instruction_hex": first.hex(),
                  "remaining": ["callee continuation and return", "functional application claim"]}


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("app_bin", type=Path)
    p.add_argument("edge_json", type=Path)
    p.add_argument("edge_lean", type=Path)
    p.add_argument("--proof-out", type=Path)
    args = p.parse_args(argv)
    try:
        with tempfile.TemporaryDirectory(prefix="rv2lean-handoff-") as directory:
            text, result = checked_handoff(args.elf.read_bytes(), args.app_bin.read_bytes(),
                                           json.loads(args.edge_json.read_text()), args.edge_lean.read_text(),
                                           Path(directory))
            if args.proof_out is not None:
                if args.proof_out.suffix != ".lean":
                    raise ValueError("proof output must end in .lean")
                with args.proof_out.open("x") as out:
                    out.write(text)
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        p.exit(2, f"handoff check rejected: {exc}\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
