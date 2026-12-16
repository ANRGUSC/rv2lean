"""Propose additional observations. The output must preserve the old domain
and exhibit a concrete input excluded by it, both as Lean theorems."""
from types import SimpleNamespace
from firmware import select
from fast import decode
from lift import Insn
from inputs import explored, FIELD_RESULT
from sparse import search_graph, loaded_theorem
from probe import proposals


def decoded(words,driver):
    for word in words:
        result = decode(int(word))
        yield Insn(*result) if result else None


def variants(raw,x,report):
    info = {}
    args = SimpleNamespace(symbol=None,address=x["address"],size=x["bytes"],auto=True,
                           include=[],target=[],explore=True,sparse=True,esp32_c3=False,idf_app=None)
    span,_ = select(raw,args,info)
    targets = {int(k,0):tuple(int(v,0) for v in ([vs] if isinstance(vs,str) else vs))
               for k,vs in info["indirect"].items()}
    refused = {int(k,0):v for k,v in info["refused"].items()}
    g = search_graph(span,info,targets,refused,decoded)
    info.update(refine=True)
    plans = proposals(g,info,512,record=True)
    blocked = {int(p,0) for p in report["flow"]["blocked"]}
    fields = set(report["witness"]["fields"])
    seen = set()
    for plan in plans:
        extra = tuple(sorted(set(plan["fields"])-fields))
        if extra and extra not in seen and not blocked.intersection(plan["visited"]):
            seen.add(extra)
            yield plan


def extension(name,plan,sparse):
    # Reuse descriptor rendering and frame statements from the main backend.
    source = explored("",name,plan)
    witness = (source[:source.index("def publicLayout")] +
               source[source.index("def witnessMemory"):source.index("set_option maxRecDepth")])
    footer = FIELD_RESULT.replace("Flow.Layout.entry_observe _ v h.1",
                                  "Flow.Layout.choose_entry _ _ _ v h")
    namespace = name+".Wider"
    src = f"""
namespace {namespace}
namespace Extra
{witness}
end Extra

def publicLayout := Flow.Layout.choose layoutCheck fieldAddresses Extra.fieldAddresses
def entryConditions := Flow.Layout.acceptsEither layoutCheck fieldAddresses Extra.fieldAddresses

theorem preserve (v : Flow.Values) (old : {name}.entryConditions v) : entryConditions v :=
  Flow.Layout.preserve _ _ _ v old

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 32768 in
theorem strictly_larger : ∃ v, entryConditions v ∧ ¬{name}.entryConditions v :=
  Flow.Layout.strict layoutCheck fieldAddresses Extra.fieldAddresses Extra.witnessMemory
    Extra.witnessRegs 1048576 rfl (by decide +kernel) (by decide +kernel)

theorem inhabited : ∃ v, entryConditions v := by
  obtain ⟨v,ok,_⟩ := strictly_larger
  exact ⟨v,ok⟩

{footer}end {namespace}
"""
    return loaded_theorem(src,namespace,"descriptors") if sparse else src
