# Reproducing the NFM 2027 evaluation

[manifest.json](manifest.json) lists every cohort, count, assumption, image hash and known miss of
the RV2Lean evaluation for NASA Formal Methods 2027. A script computes all counts from the committed
records. Nobody types them in.

**Read the counts this way.** Each cohort keeps its own row, and each run on it keeps its own role.
Nothing is pooled into one percentage. `null` means not measured. A closed summary holds for the
inputs in a generated domain, so it is not a proof that the function meets its specification. The
counts fill no measure of the CC2Lean scorecard, which defines its measures differently.

## 1. Check the manifest, a few seconds

You need Git and Python 3.11 or later. Use a full clone, because the check reads the frozen commit
and the `v0.3.0` tag.

```sh
git clone --branch multi-agent https://github.com/ANRGUSC/rv2lean.git && cd rv2lean
python3 evaluation/nfm2027/freeze.py --check
```

This recomputes every count and compares every hash. It reads recorded results and does not run Lean.
The tests change one record, hash or count at a time and require the check to fail. They also compare
the counts with the older report scripts, which are separate code. One of those needs pyelftools.

```sh
python3 -m pip install -r requirements.txt
python3 -m unittest discover -s evaluation/nfm2027
```

## 2. Check the bundled proofs, minutes

Install [Elan](https://github.com/leanprover/elan). It fetches the pinned Lean.

```sh
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker Logic Machine RV2Lean Spec Generated Examples Advanced
```

The audit prints the theorem count and the axioms, which `proof-audit.json` records. `leanchecker` then
replays the proofs in the kernel. To rebuild
the 18 images from C and Rust and compare them with two emulators, use `tools/verify.sh` with the
compilers in [check.yml](../../.github/workflows/check.yml).

## 3. Check the firmware proofs without the images, one to two hours

```sh
python3 tools/check_firmware.py
```

This builds, audits and replays all firmware modules, one at a time. With the image checks of step 4 it
took just over two hours on a shared machine with 4 cores and 15 GB of memory. The largest process we saw
used 4.6 GB.

## 4. Regenerate the firmware record, needs the three image pairs

The record ties the proofs to the exact ELF and app files. The images are not in the repository.
Their hashes are in the manifest under `firmware.images`. The originals
are kept in a draft release that people with write access can open. Others need a copy from the
maintainers. A new build has other hashes and is rejected. The
[firmware guide](../../benchmarks/firmware-c3/README.md#rebind-all-proof-inputs-to-the-original-firmware)
has the download and unpacking commands, which fill `build/pairs`.

```sh
python3 evaluation/nfm2027/regenerate.py build/pairs
```

The last command is the only one needed after firmware sources change. Commit first, because the
results are bound to the current commit. It runs the evaluation, audits the library and writes
`firmware-evidence.json`, `proof-audit.json` and `manifest.json`. It writes nothing if a step fails.
The [v0.3.0 record](../../benchmarks/firmware-c3/development-evidence.json) is never touched, and the
check fails if it changes.

An independent run on another machine must give the same bytes. The
[replay workflow](../../.github/workflows/original-pairs.yml) does this on GitHub when it is started with
`against` set to `evaluation/nfm2027/firmware-evidence.json`. By hand, go to the frozen commit, and
return with `git checkout -` afterwards. Compare its SHA-256 with
`firmware.record.sha256`:

```sh
git checkout "$(python3 -c 'import json; print(json.load(open("evaluation/nfm2027/manifest.json"))["source"]["commit"])')"
python3 tools/firmware_evaluation.py build/pairs | sha256sum
```

To use a run made elsewhere, pass its output and its error log:
`regenerate.py --record firmware-evidence.json --log firmware.log`.

`freeze.py --check` keeps passing when firmware sources change later, because the record is bound to
its own commit. It prints how many changed. Add `--current` to fail in that case.

## 5. Run the function cohorts again, hours

These reruns need Debian 13 compilers and network access to the pinned upstream projects.

| Cohort | Commands |
|---|---|
| development-800, first run of held-out-200 | [Corpus guide](../../benchmarks/corpus/README.md#reproduce-the-frozen-comparison) |
| held-out-200, later replay | [Replay](../../benchmarks/corpus/HELDOUT.md#reproduction) |
| fresh-200 | [fresh.py](../../benchmarks/corpus/fresh.py), then [evaluate.py](../../benchmarks/corpus/evaluate.py), at the [frozen version](../../benchmarks/corpus/DOMAINS.md) |
| six-project-200 | [Protocol](../../benchmarks/corpus/BLIND-PROTOCOL.md), later proofs in [ADVANCES.md](../../benchmarks/corpus/ADVANCES.md#reproduction) |
| Input coverage | [ADMISSION.md](../../benchmarks/corpus/ADMISSION.md#reproduce), and the [unseen protocol](../../benchmarks/corpus/UNSEEN-PROTOCOL.md) |
| Compiler probes, Espressif builds | [Probes](../../benchmarks/README.md), [Espressif](../../benchmarks/esp32/README.md) |

Use a scratch checkout, since the scripts overwrite the recorded tables. Time limits decide some
outcomes, so a slower or busier machine can close fewer functions.

## What cannot be reproduced

- **First runs.** Every cohort has now been seen. A rerun repeats the numbers, not the first look.
- **The best-of-campaigns development row.** It combines many runs, some with supplied layouts. No
  single command produces it.
- **Exact images in the coverage audits.** They were rebuilt with Clang 19.1.1 in place of 19.1.7, and
  most entry bytes match but full ELF hashes differ.
- **Figures under `quoted_figures`.** The emulator run counts, the matching entry bytes and the 95%
  interval were published without the raw data. The manifest quotes them with their source line.
- **Held-out firmware.** None of its six claims is closed. The Tasmota image was compared once with the
  frozen TS-OFF checker and rejected, so a later attempt on it is not a first look. The gateway and
  ESPHome images have not been opened.
- **Hardware.** Nothing here was run on a physical ESP32-C3.
