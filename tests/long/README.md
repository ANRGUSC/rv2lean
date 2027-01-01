# Functions for tests/long.sh

The eight C files were written by an agent that had only a description of four shapes in words and had not seen the development function that the rules were first needed for. They are unchanged.
`contracts.py` translates that agent's contracts. `held.c` is different: it holds two controls for the old way, unrolling, written by the author of the rules. They prove without these rules.

| function | shape | in the test |
|---|---|---|
| lighthouse_sweep, loom_weave | a loop reads one byte more than the loop before has filled | proved with two summaries |
| ski_lift | a count shifted above a kind, stored and read back, bounds a loop | proved |
| seed_bank | a short loop, then a long fixed part | proved by the run with summaries first |
| lighthouse_sweep_wrong, seed_bank_wrong | one wrong value or round | refused |
| mill | a long run where the end of a path with summaries can't be proved | proved by unrolling after that |
| jar | a long run in which no loop has a summary | proved by unrolling alone |
| bell_tower, bakery_oven, tram_battery, beehive_honey | see docs/prove-contract.md | not run: open, the last three at a limit |
