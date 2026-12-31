#!/usr/bin/env python3
"""Reduce the messages of a run to general causes: fixed phrases and numbers (addresses, counts, statistics), never a term.
For runs of a cohort function, whose terms must not be published. Reads the log on stdin; lines that fit no phrase are counted."""
import re, sys
REASONS = [
    (r'a condition that is not linear', 'a condition that is not linear'),
    (r'a condition that gives no bound', 'a condition that gives no bound'),
    (r'a condition that is not about the index alone', 'a condition that is not about the index alone'),
    (r'a condition on data', 'a condition on data'),
    (r'not shown at pc (\d+)', 'a side condition is not shown at pc {0}'),
    (r'a store at .* at pc (\d+) may change a value at a known place', 'a store at pc {0} may change a value at a known place'),
    (r'a read at .* may see a value at a known place, at pc (\d+)', 'a read at pc {0} may see a value at a known place'),
    (r'a read at .* may see one of many values at known places, at pc (\d+)', 'a read at pc {0} may see one of many values at known places'),
    (r'a read at .* may or may not see the store at .*, at pc (\d+)', 'a read at pc {0} may or may not see a store'),
    (r'a read at an unknown place .* at pc (\d+)', 'a read at an unknown place at pc {0}'),
    (r'a read at .* of values of (\d+) bytes, at pc (\d+)', 'a read of values of {0} bytes at pc {1}'),
    (r'register (\d+) depends on its value before', 'register {0} depends on its value before'),
    (r'a stored value depends on earlier iterations', 'a stored value depends on earlier iterations'),
    (r'the stored values differ', 'the stored values differ'),
    (r'several stores to a block in one iteration', 'several stores to a block in one iteration'),
    (r'the stores differ between iterations', 'the stores differ between iterations'),
    (r'stores of different size', 'stores of different size'),
    (r'the stores are not next to each other', 'the stores are not next to each other'),
    (r'no fixed growth of the registers', 'no fixed growth of the registers'),
    (r'the index may wrap', 'the index may wrap'),
    (r'nothing holds at the head', 'nothing holds at the head'),
    (r'no way back', 'no way back'),
    (r'one path for each value of', 'one path for each value of a term'),
    (r'a long iteration', 'a long iteration'),
    (r'region (\d+) may be shorter than (\d+) bytes at pc (\d+)', 'region {0} may be shorter than {1} bytes at pc {2}'),
    (r'no small range for .* at pc (\d+)', 'no small range for a value at pc {0}'),
    (r"address .* is outside the file's data at pc (\d+)", "an address is outside the file's data at pc {0}"),
    (r'address .* not understood at pc (\d+)', 'an address is not understood at pc {0}'),
    (r'stack access at offset (\d+) of (\d+) at pc (\d+)', 'stack access at offset {0} of {1} at pc {2}'),
    (r'jump to .* at pc (\d+)', 'a jump to an unknown place at pc {0}'),
    (r'trap instruction at pc (\d+)', 'trap instruction at pc {0}'),
    (r'a block is not as expected after an iteration', 'a block is not as expected after an iteration'),
    (r'an iteration changes a value at a known place', 'an iteration changes a value at a known place'),
    (r'more than (\d+) symbolic steps \((\d+) paths done', 'more than {0} symbolic steps ({1} paths done)'),
    (r'leaf at end of path (\d+) open', 'the leaf at the end of path {0} is open'),
    (r'check of a leaf', 'the check of a leaf failed'),
    (r'register x(\d+) is not restored', 'register x{0} is not restored'),
    (r'data block (\d+) is written but not declared', 'data block {0} is written but not declared'),
    (r'region (\d+) is written at known and at unknown places', 'region {0} is written at known and at unknown places'),
    (r'excessive memory consumption', 'memory limit of the Lean process'),
    (r'^registers', 'the registers do not grow as guessed'),
    (r'^stopped', 'stopped'),
]
LEAF = [(r'contract_arith: open', 'contract_arith: open'), (r'contract_near: open', 'contract_near: open'), (r'contract_filled: (open|a place)', 'contract_filled: {0}'),
        (r'contract_table', 'contract_table'), (r'contract_end: open', 'contract_end: open'), (r'unsolved goals', 'unsolved goals'), (r'contract_words', 'contract_words')]


def reason(text, more=()):
    for pat, phrase in [*REASONS, *more]:
        m = re.search(pat, text)
        if m:
            return phrase.format(*m.groups())
    return f'another cause ({len(text)} characters, not shown)'


other, out, log = 0, [], []
for line in sys.stdin:
    line = line.rstrip('\n')
    m = re.search(r'contract-run (\{[^{}]*\})', line)
    if m:
        out.append('contract-run ' + m[1])
    elif m := re.search(r'\[RV2Lean\.loop\] loop at (\d+): (a plan|nothing to summarise|literal count (\d+|none), (long|not long)|a store met recorded values: the run with summaries first is asked for|the split of a trial run comes before the loop)$', line):
        out.append(f'loop at {m[1]}: {m[2]}')
    elif m := re.search(r'\[RV2Lean\.loop\] loop at (\d+): no plan: (.*)', line):
        out.append(f'loop at {m[1]}: no plan: {reason(m[2])}')
    elif m := re.search(r'\[RV2Lean\.loop\] the run with summaries first: (.*)', line):
        out.append('the run with summaries first: ' + reason(m[1], LEAF))
    elif m := re.search(r'\[RV2Lean\.loop\] (the run with summaries first starts|leaf \d+: \d+ ms)$', line):
        out.append(m[1])
    elif m := re.search(r'^\S+\.lean:(\d+):\d+: error: (.*)', line):
        out.append(f'error at line {m[1]}: ' + reason(m[2], LEAF))
    elif m := re.search(r'depends on axioms: \[([A-Za-z., ]*)\]', line):
        out.append('axioms: ' + m[1])
    elif re.search(r'excessive memory consumption|dumped core|Killed', line):
        out.append('the Lean process ended at its memory limit')
    elif m := re.fullmatch(r'RVLOG (\d+) second run failed: (.*)', line):
        log.append((int(m[1]), 'second run failed: ' + reason(m[2], LEAF)))
    elif m := re.fullmatch(r'RVLOG (\d+) ((omega[?!]|plan at|blocked at|literal count at|summary at|split before the loop at|path|step|leaf|first run without proofs|second run starts)[A-Za-z0-9 :]*)', line):
        log.append((int(m[1]), m[2]))
    elif line.strip():
        other += 1
# repeated lines once, with their number
seen = {}
for l in out:
    seen[l] = seen.get(l, 0) + 1
for l, n in seen.items():
    print(l if n == 1 else f'{l}  (x{n})')
print(f'{other} other lines not shown')
# the log of a run that may have ended at a limit: all but the calls to omega, then the last lines, and the slowest calls
if log:
    t0 = log[0][0]
    calls, slow, start, steps = 0, [], None, 0
    quiet = sum(1 for _, x in log if x.startswith('plan at')) > 40
    for t, text in log:
        if text.startswith('omega?'):
            start, calls = (t, text), calls + 1
        elif text.startswith('omega!'):
            if start and t - start[0] >= 1000:
                slow.append(f'{(start[0] - t0) / 1000:.1f} s: {start[1]} took {t - start[0]} ms')
            start = None
        elif text.startswith(('step', 'path')) or (text.startswith('plan at') and quiet):
            steps += 1
        else:
            print(f'log {(t - t0) / 1000:.1f} s: {text}')
    print(f'log: {calls} calls to omega; slow ones: {slow[-8:]}; {steps} lines about steps and paths')
    print('log, last lines:', [f'{(t - t0) / 1000:.1f} s: {x}' for t, x in log[-6:]])
