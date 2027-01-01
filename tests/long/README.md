# Functions for tests/long.sh

All C files but `held.c` were written by agents that had only descriptions of shapes in words and had not seen the development function that the rules were first needed for. The files are unchanged,
and `contracts.py` translates those agents' contracts. Two choices of form in it: the 64 chart values of `seed_bank` and `beehive_honey` are written as the constants that the description gives, not as the recursion
behind them, and what the static buffers of `lighthouse_sweep` and `loom_weave` hold at the end is left out, because a contract here speaks about the caller's regions only.
`held.c` holds controls for unrolling by the author of the rules.

| function | shape | what happens | in the test |
|---|---|---|---|
| seed_bank, kettle_chime_m, turnstile_tally_m, lantern_parade | a short fill bounded by a second input, then long fixed work | SHAPE_C | yes, with the route |
| lighthouse_sweep, loom_weave | a loop reads one byte more than the loop before has filled | proved, two summaries | yes |
| ski_lift | a count kept above a kind, stored and read back, bounds a loop | proved | yes |
| lighthouse_sweep_wrong, ski_lift_wrong, seed_bank_wrong, kettle_chime_wrong, turnstile_tally_wrong, kettle_chime_m_wrong | one wrong value, round or bound | not proved | three of them |
| kettle_chime, kiln_glaze, turnstile_tally | as the first row, with a literal bound of the count | proved by unrolling, as before these rules | kettle_chime |
| bakery_oven | as the first row, with 64 bytes that are each changed eight times | open: memory limit, by both ways | no |
| tram_battery, beehive_honey | long work on 64 bytes, a loop without a plan | open: memory limit; time limit in the dry run | no |
| bell_tower | a count read back from four bytes, one of two loops | open: the end of a path | no |
| carousel_spin, snowball_roll | EDGE | EDGE2 | no |
| mill | a long run where the end of a path with summaries can't be proved | proved by unrolling after that | yes, with the route |
| mill_seen | the same, and it reads a start value that the result doesn't need | `unconditional`: proved without the start value | yes |
| jar | a long run in which no loop has a plan | proved by unrolling alone | `tests/long.sh jar` |
