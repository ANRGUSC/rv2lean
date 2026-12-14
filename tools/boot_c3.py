"""Boot the merged flash, require the interrupt result and stop the emulator."""
import json
import subprocess as sp
import sys
from pathlib import Path

out = Path(sys.argv[1]).resolve()
flash = out / "merged.bin"
image = (out / "rv2lean_c3.bin").read_bytes()
manifest = json.loads((out / "flasher_args.json").read_text())
offset, = [int(k, 0) for k, v in manifest["flash_files"].items() if v == "rv2lean_c3.bin"]
if flash.read_bytes()[offset:offset+len(image)] != image:
    raise SystemExit("Merged flash has different application bytes")
args = ["qemu-system-riscv32", "-machine", "esp32c3", "-nographic", "-no-reboot",
        "-drive", f"file={flash},if=mtd,format=raw,snapshot=on"]
with sp.Popen(args, stdout=sp.PIPE, stderr=sp.STDOUT, stdin=sp.DEVNULL) as proc:
    try:
        log, _ = proc.communicate(timeout=8)
    except sp.TimeoutExpired:
        # app_main returns to the scheduler, so a live emulator is expected.
        proc.terminate()
        try:
            log, _ = proc.communicate(timeout=4)
        except sp.TimeoutExpired:
            proc.kill()
            log, _ = proc.communicate()
(out / "boot.log").write_bytes(log)
print(log.decode(errors="replace"))
if (log.count(b"RV2LEAN_OK timer-isr task merge") != 1 or b"RV2LEAN_FAIL" in log
        or b"Returned from app_main()" not in log or b"Guru Meditation" in log):
    raise SystemExit("C3 boot failed or interrupt test did not finish")
