# Prior-art build ledger

Review host was Debian 13 x86-64 with 9 logical CPUs, about 10 GB RAM and a 20 GB workspace. See [the exact checkouts](upstream.lock). Each checkout used its own toolchain. Long probes were bounded to allow multiple mutually incompatible Lean distributions to fit. A timed-out probe is inconclusive. Source inspection of an upstream theorem is separate from local proof validation.

| Repository | Command or scope | Result during selection |
|---|---|---|
| riscv-decomp | lake build | First 270 s probe compiled part of the pinned zkVM dependency. Retried with the existing build cache. |
| riscv-zkvm | lake build | Compiled RV64 and lean-sail modules. No full Sail audit claimed. |
| openvm-fv | lake build | 125 s probe timed out resolving the LeanRV, LeanZKCircuit and Mathlib dependency graph. |
| risc0-lean4 | lake build at mirror pin | 160 s probe timed out cloning Mathlib with the 2022 toolchain. Original URL returned 404 to the connector and git could not clone it. |
| pico-fv | lake build | Pinned release candidate, separate 125 s probe. |
| isla-lean | cd lean && lake build | Generated examples and proofs built, initial full probe timed out and was resumed. No live Isla trace generation. |
| code-refinement | bash lean/Machine/RiscV/check.sh | Failed the upstream source audit on Call.lean. No waiver applied. |
| code-refinement | python3 scripts/build.py Machine.RiscV.Decode.Decode Machine.RiscV.Proofs.Regression Machine.RiscV.Proofs.EdgeChecks | **Passed**, including Logic.Model and Machine.RiscV.Model.Specification. The three modules to vendor have no dependency on Call.lean. |
| sail-riscv | cmake -B build -DCMAKE_BUILD_TYPE=Release -DENABLE_RISCV_TESTS=OFF, then cmake --build build --target csim -j2 | First configure lacked Sail. Retried with official Sail 0.20.3 binary and system GMP. |
| opencompl/riscv-lean | lake build | 125 s probe built RISCV.Instructions, timed out before equivalence proofs. |
| opencompl/sail-riscv-lean | lake build | Separate 125 s probe with its pinned lean-sail v5. |
| aeneas | make build | Blocked by absent Charon binary even after cloning required f981ec14. OCaml/Dune also absent. |
| charon | make build | Pinned nightly installed. Added missing rustfmt and retried with two Cargo jobs. |

Versions 4.26, 4.28-rc1, 4.29 and 4.32.2 were streamed without static archives, sources or IDE indexes for library probes. Unused static archives for 4.33 and 4.36 were also removed for space. The selected 4.35.0 installation is complete. These probes cannot establish whether all upstream native build targets work in a fully provisioned environment.
