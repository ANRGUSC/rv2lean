"""Last-resort two-register rankings for observed loop back edges.

Z3 proposes bounded coefficients. The check uses a Nat expression in the
ordinary Cert.loop proof, with no Z3 premise or executable solver in Lean.
"""
from importlib.util import find_spec

MASK = 2**32-1


def weighted(samples,edges,skip=()):
    if not edges or find_spec("z3") is None:
        return None
    # Project away invariant registers and duplicate differences before
    # importing the solver. Each row represents a real back edge.
    deltas = {}
    for reg in range(1,32):
        if reg in skip:
            continue
        column = tuple(samples[i-1][reg]-samples[i][reg] for i in edges)
        if any(column):
            deltas.setdefault(column,reg)
    if len(deltas)<2:
        return None
    rows = set(zip(*deltas))
    if any(not any(row) for row in rows):
        return None
    import z3
    solver = z3.SolverFor("QF_LIA")
    solver.set(timeout=200)
    coeffs = [z3.Int(f"c{r}") for r in deltas.values()]
    for c in coeffs:
        solver.add(c>=-64,c<=64)
    # The generator's factored rank terms have at most two operands.
    solver.add(z3.Sum([z3.If(c==0,0,1) for c in coeffs])==2)
    for row in sorted(rows):
        solver.add(z3.Sum([c*d for c,d in zip(coeffs,row) if d])>0)
    if solver.check()!=z3.sat:
        return None
    model = solver.model()
    weights = {r:model[c].as_long() for r,c in zip(deltas.values(),coeffs)}
    weights = {r:c for r,c in weights.items() if c}
    # Validate even the untrusted hint before generating potentially costly
    # proof obligations. A negative weight uses an unsigned complement.
    if len(weights)!=2 or any(sum(c*(samples[i-1][r]-samples[i][r])
            for r,c in weights.items())<=0 for i in edges):
        return None
    def term(r,c):
        v = f"v.get {r}" if c>0 else f"({MASK} - v.get {r})"
        return f"{abs(c)} * {v}"
    return " + ".join(term(r,c) for r,c in weights.items())
