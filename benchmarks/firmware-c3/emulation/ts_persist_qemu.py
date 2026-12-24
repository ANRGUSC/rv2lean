#!/usr/bin/env python3
"""Replay the TS-PERSIST counterexample on the original TS-D image in QEMU.

Old setting: PowerOnState 1 (relay on after power-up). New setting: 0 (off).
`control` makes no change to the firmware's behaviour. `forced` makes one
lfs_file_opencfg call return LFS_ERR_NOMEM, during the save that carries the
new setting. Both then cut power, boot again and read the policy and relay.
Finally each boots a copy without /.settings, which shows the NVS copy.

Emulator-only changes: Wi-Fi start-up is skipped once and its saved enable
flag cleared (QEMU has no radio), and the emulated watchdog is disabled.
The failed open is injected. This does not show that it occurs in the field.

Needs Espressif QEMU, gdb-multiarch and `pip install littlefs-python`.
"""
import argparse, hashlib, re, shutil, signal, socket, struct, subprocess, time, zlib
from pathlib import Path

from littlefs import LittleFS

APP_SHA = "5e092824920caef2b9f2aa335f46fb9ec6341428ef06a5caa5e0f87860826c85"
ELF_SHA = "b347df7d4dcb3b747e5e900de74ee0518c387f52791fa2e76912a59be2115434"
WIFI_CONNECT, WIFI_CONFIG = 0x42012028, 0x42014472
SAVE_FILE, LFS_OPEN = 0x4203D5CE, 0x4210D60A
FS_START, FS_END = 0x3B0000, 0x400000
GDB = "set pagination off\nset confirm off\ntarget remote 127.0.0.1:{port}\n"
SKIP_WIFI = GDB + f"""hbreak *{WIFI_CONNECT:#x}
commands
silent
set var Settings->flag4.network_wifi=0
set $pc=$ra
continue
end
hbreak *{WIFI_CONFIG:#x}
commands
silent
set $pc=$ra
continue
end
continue
"""
FAIL_OPEN = GDB + f"""hbreak *{SAVE_FILE:#x} if Settings->poweronstate==0
continue
printf "HIT save of %s, count %lu, policy %d\\n", (char*)$a0, Settings->save_flag, Settings->poweronstate
delete
thbreak *{LFS_OPEN:#x}
continue
printf "HIT open: returning LFS_ERR_NOMEM once\\n"
set $a0=-12
set $pc=$ra
detach
quit
"""


def free_port():
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0))
        return s.getsockname()[1]


class Device:
    def __init__(self, args, flash, log):
        self.args, self.flash, self.log = args, flash, open(log, "w")
        self.proc = self.debugger = None

    def start(self, script=None):
        serial, self.gdb_port = free_port(), free_port()
        cmd = [self.args.qemu, "-M", "esp32c3", "-m", "4M", "-display", "none",
               "-monitor", "none", "-drive", f"file={self.flash},if=mtd,format=raw",
               "-global", "driver=timer.esp32c3.timg,property=wdt_disable,value=true",
               "-serial", f"tcp:127.0.0.1:{serial},server=on,wait=on",
               "-gdb", f"tcp:127.0.0.1:{self.gdb_port}"] + (["-S"] if script else [])
        self.proc = subprocess.Popen(cmd, stdin=subprocess.DEVNULL,
                                     stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        for _ in range(50):
            try:
                self.sock = socket.create_connection(("127.0.0.1", serial))
                break
            except OSError:
                time.sleep(0.1)
        self.sock.settimeout(0.2)
        if script:
            self.debug(script)
        return self.until("Project tasmota", 60)

    def debug(self, script):
        path = Path(str(self.flash) + ".gdb")
        path.write_text(script.format(port=self.gdb_port))
        self.debug_log = Path(str(self.flash) + ".gdb.log")
        with self.debug_log.open("w") as out:
            self.debugger = subprocess.Popen(["gdb-multiarch", "-q", "-batch", "-x", path, self.args.elf],
                                             stdin=subprocess.DEVNULL, stdout=out, stderr=out)

    def read(self, seconds):
        end, out = time.time() + seconds, ""
        while time.time() < end:
            try:
                data = self.sock.recv(65536)
            except socket.timeout:
                continue
            except OSError:
                break
            if not data:
                break
            out += data.decode("latin1").replace("\0", "")
        self.log.write(out)
        self.log.flush()
        return out

    def until(self, pattern, seconds):
        end, out = time.time() + seconds, ""
        while time.time() < end:
            out += self.read(0.3)
            if re.search(pattern, out):
                return out + self.read(0.6)
        raise TimeoutError(f"no {pattern!r} in {out[-800:]!r}")

    def send(self, command, pattern, seconds=20):
        self.log.write(f"\n>>> {command}\n")
        self.sock.sendall((command + "\n").encode())
        return self.until(pattern, seconds)

    def boot(self):
        """Boot and read (source, save count, policy, relay). Retry if the
        emulated UART drops input. A boot can save settings, so each retry
        starts from the same flash contents."""
        initial = self.flash.read_bytes()
        for _ in range(8):
            self.flash.write_bytes(initial)
            text = self.start() + self.read(4)
            try:
                policy = self.send("PowerOnState", r'PowerOnState":\d', 4)
                relay = self.send("Power1", r'POWER":"\w+', 4)
            except TimeoutError:
                self.power_cut()
                continue
            source, count = re.search(r"Loaded from (\w+), Count (\d+)", text).groups()
            return {"source": source, "count": int(count),
                    "policy": int(re.search(r'PowerOnState":(\d)', policy)[1]),
                    "relay": re.search(r'POWER":"(\w+)', relay)[1]}
        raise TimeoutError("console never answered")

    def power_cut(self):
        for p in (self.debugger, self.proc):
            if p and p.poll() is None:
                p.send_signal(signal.SIGKILL)
                p.wait()
        self.sock.close()


def make_flash(args, out):
    factory, app = Path(args.factory).read_bytes(), Path(args.app).read_bytes()
    flash = bytearray(b"\xff" * 0x400000)
    flash[:0x10000] = factory[:0x10000]  # bootloader and partition table
    flash[0xE0000:0xE0000 + len(app)] = app
    seq = struct.pack("<I", 1)  # select app0
    entry = seq + b"\xff" * 20 + struct.pack("<II", 2, zlib.crc32(seq, 0xFFFFFFFF))
    flash[0xE000:0x10000] = entry.ljust(0x2000, b"\xff")
    out.write_bytes(flash)


def without_settings_file(flash):
    data = bytearray(flash.read_bytes())
    fs = LittleFS(block_size=4096, block_count=(FS_END - FS_START) // 4096, mount=False,
                  read_size=128, prog_size=128, cache_size=512, lookahead_size=128)
    fs.context.buffer = data[FS_START:FS_END]
    fs.mount()
    fs.remove("/.settings")
    data[FS_START:FS_END] = fs.context.buffer
    return data


def run(args, name, base):
    flash = args.out / f"{name}.bin"
    shutil.copy(base, flash)
    dev = Device(args, flash, args.out / f"{name}.log")
    try:
        before = dev.boot()
        assert (before["policy"], before["relay"]) == (1, "ON"), before
        if name == "forced":
            dev.debug(FAIL_OPEN)
            time.sleep(8)
        text = dev.send("PowerOnState 0", r'PowerOnState":0', 40) + dev.read(8)
        dev.send("PowerOnState", r'PowerOnState":0')
        if name == "forced":
            dev.debugger.wait(30)
            hits = dev.debug_log.read_text()
            assert "count" in hits and "HIT open" in hits, hits
            assert "TFS: Save failed" in text, text
        dev.power_cut()
        no_file = without_settings_file(flash)  # taken at the cut, before any new save
        after = dev.boot()
        dev.power_cut()
        flash.write_bytes(no_file)
        nvs = dev.boot()
        assert nvs["source"] == "NVS", nvs
        return {"before": before, "after power cut": after, "NVS copy": nvs}
    finally:
        dev.power_cut()


def run_until_answered(args, name, base):
    """Repeat a run only if the emulated console stopped answering."""
    for _ in range(6):
        try:
            return run(args, name, base)
        except TimeoutError as error:
            print(f"{name}: run discarded, console stopped answering ({str(error)[:60]})", flush=True)
    raise SystemExit("too many discarded runs")


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--qemu", required=True)
    p.add_argument("--app", required=True, help="original TS-D firmware.bin")
    p.add_argument("--elf", required=True, help="original TS-D firmware.elf")
    p.add_argument("--factory", required=True, help="tasmota32c3.factory.bin v15.6.0 (bootloader, partitions)")
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--repeat", type=int, default=1)
    args = p.parse_args()
    for path, want in ((args.app, APP_SHA), (args.elf, ELF_SHA)):
        got = hashlib.sha256(Path(path).read_bytes()).hexdigest()
        if got != want:
            p.error(f"{path}: sha256 {got}, expected {want}")
    args.out.mkdir(parents=True, exist_ok=True)
    base = args.out / "setup.bin"
    for attempt in range(6):
        make_flash(args, base)
        dev = Device(args, base, args.out / "setup.log")
        try:
            dev.start(SKIP_WIFI)
            break
        except TimeoutError:
            print("setup: boot stalled, starting again", flush=True)
            dev.power_cut()
    else:
        raise SystemExit("setup never booted")
    try:
        dev.read(4)
        for command, reply in (("SetOption65 1", "SetOption65"), ("PowerOnState 1", 'PowerOnState":1')):
            dev.send(command, 'RESULT = {"' + reply)
        dev.send("GPIO3 224", "Project tasmota", 40)  # Relay1; restarts
        dev.read(5)
    finally:
        dev.power_cut()
    ok = True
    for name, policy, relay in [("control", 0, "OFF"), ("forced", 1, "ON")] * args.repeat:
        result = run_until_answered(args, name, base)
        got, nvs = result["after power cut"], result["NVS copy"]
        good = (got["source"], got["policy"], got["relay"]) == ("File", policy, relay)
        good &= (nvs["policy"], nvs["relay"]) == (0, "OFF")
        good &= (got["count"] < nvs["count"]) == (name == "forced")
        ok &= good
        print(f"{name}: {'as expected' if good else 'UNEXPECTED'}", flush=True)
        for stage, values in result.items():
            print(f"  {stage:16} {values}", flush=True)
    raise SystemExit(0 if ok else 1)


if __name__ == "__main__":
    main()
