import Cleap.Bridge.P6Client

/-!
# Cleap.Bridge.B7BindingSearch: what the binding search still uses of `Completes` (step B7, Y5)

doc/TASK-B7.md Y5. The binding search is not migrated in step B7. For each public theorem whose
statement still assumes `Completes` (the 48 of step P6's I6, `Cleap.Bridge.P6Client`, and the
ones step B7 adds in `KicsLean.Capability`), this module lists which of `Completes`'s facts its
proof reaches, through the theorems and definitions it uses:

* `good_scoped` (goodness gives S1's scope), `children_ws` (well-scoped children, W3) and
  `simulate` (the search along a valuation) have counterparts on the split interface
  (`Simulates`);
* `has_instance` (untyped existence of an instance, S3) has none: it is the fact that fails for a
  good, typed pair (step P4, `Cleap.Tests.ProdP5`), and the split interface replaces it with the
  typed lemma.

A theorem that reaches no field uses `Completes` only to pass goodness through (`Completes.Good`).
The list is pinned; `doc/reports/REPORT-B7.md` reads it.
-/

namespace Cleap.Bridge.B7BindingSearch

open Lean Meta

/-- The facts of `Completes` (its fields other than `Good`). -/
def completesFacts : List Name :=
  [``KicsLean.Completes.good_scoped, ``KicsLean.Completes.children_ws,
    ``KicsLean.Completes.simulate, ``KicsLean.Completes.has_instance]

/-- The public theorems whose statement assumes `Completes` (the filter of step P6's I6). -/
def completesTheorems : MetaM (Array Name) := do
  let env ← getEnv
  let mut out := #[]
  for (n, ci) in env.constants.map₁.toList do
    if n.isInternal then continue
    let some mod := env.getModuleIdxFor? n |>.bind (env.header.moduleNames[·.toNat]?) | continue
    unless (`KicsLean).isPrefixOf mod || (`Cleap).isPrefixOf mod do continue
    if (`Cleap.Tests).isPrefixOf mod || (`Cleap.Meta).isPrefixOf mod then continue
    if (`KicsLean.Tests).isPrefixOf mod then continue
    unless ci matches .thmInfo _ do continue
    -- The class's own fields are the facts, not users of them.
    if n.getPrefix == ``KicsLean.Completes then continue
    if ci.type.getUsedConstantsAsSet.contains ``KicsLean.Completes then out := out.push n
  return out.qsort (·.toString < ·.toString)

/-- The facts of `Completes` reached from the value of `n`, through the values of the theorems
and definitions it uses (a worklist, bounded by the environment's size). -/
def factsReached (n : Name) : MetaM (List Name) := do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut todo := #[n]
  let mut found : NameSet := {}
  for _ in [0:env.constants.map₁.size + env.constants.map₂.toList.length + 1] do
    let some c := todo.back? | break
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    if completesFacts.contains c then found := found.insert c; continue
    let some ci := env.find? c | continue
    let some v := ci.value? (allowOpaque := true) | continue
    for d in v.getUsedConstants do
      unless seen.contains d do todo := todo.push d
  return completesFacts.filter found.contains |>.map (·.componentsRev.head!)

/-- One line per theorem: its name and the facts reached. -/
def census : MetaM (List String) := do
  let mut out := []
  for n in ← completesTheorems do
    let fs ← factsReached n
    out := out ++ [s!"{n}: {if fs.isEmpty then "Good only" else ", ".intercalate (fs.map toString)}"]
  return out

/-- How many of the listed theorems reach each fact. -/
def tally : MetaM (List (String × Nat)) := do
  let all ← (← completesTheorems).mapM factsReached
  return completesFacts.map fun f =>
    (f.componentsRev.head!.toString, (all.filter (·.contains f.componentsRev.head!)).size)

-- **Y5.** The list, and how many reach each fact.
/--
info: 45 theorems
KicsLean.Capability.GoodAtEveryFuel.untyped: Good only
KicsLean.Capability.exact_of: good_scoped, children_ws, simulate
KicsLean.Linear.Refining.bridgeX_complete: good_scoped, children_ws, simulate
KicsLean.Linear.Refining.bridgeX_exhaustive': good_scoped, children_ws, has_instance
KicsLean.Linear.Refining.bridge_complete: good_scoped, children_ws, simulate
KicsLean.Linear.Refining.bridge_exhaustive': good_scoped, children_ws, has_instance
KicsLean.Linear.Refining.classify_witnessed: good_scoped, children_ws, has_instance
KicsLean.Linear.Refining.witnessedX_sound: good_scoped, children_ws, has_instance
KicsLean.Linear.Refining.witnessed_sound: good_scoped, children_ws, has_instance
KicsLean.Refining.answers_discovered: good_scoped, children_ws, simulate
KicsLean.Refining.answers_of_covers: good_scoped, children_ws
KicsLean.Refining.covers_iff: good_scoped, children_ws, simulate
KicsLean.Refining.not_answers_of_empty: good_scoped, children_ws, simulate
KicsLean.Refining.not_answers_of_empty': good_scoped, children_ws, simulate
KicsLean.Refining.searchFair_discovers: good_scoped, children_ws, simulate
KicsLean.Refining.searchOver_answers: good_scoped, children_ws
KicsLean.Refining.searchOver_answers_of_covers: good_scoped, children_ws
KicsLean.Refining.searchOver_complete: good_scoped, children_ws, simulate
KicsLean.Refining.searchOver_covers_iff: good_scoped, children_ws, simulate
KicsLean.Refining.searchOver_discovers: good_scoped, children_ws, simulate
KicsLean.Refining.searchOver_exact: good_scoped, children_ws, simulate
KicsLean.Refining.searchOver_has_instance: good_scoped, children_ws, has_instance
KicsLean.Refining.searchOver_not_answers_of_empty: good_scoped, children_ws, simulate
KicsLean.Refining.search_answers: good_scoped, children_ws
KicsLean.Refining.search_complete: good_scoped, children_ws, simulate
KicsLean.Refining.search_exact: good_scoped, children_ws, simulate
KicsLean.Refining.search_has_instance: good_scoped, children_ws, has_instance
KicsLean.Refining.search_wellScoped: children_ws
KicsLean.Tests.GoodProgram.complete: good_scoped, simulate
KicsLean.Tests.GoodProgram.has_instance: good_scoped, children_ws, has_instance
KicsLean.Tests.GoodProgram.wellScoped: children_ws
KicsLean.capsule_decided_agree: good_scoped, children_ws, simulate
KicsLean.capsule_decided_eq: good_scoped, children_ws, simulate
KicsLean.capsule_isEmpty_iff: good_scoped, children_ws, simulate
KicsLean.capsule_mem_iff: good_scoped, children_ws, simulate
KicsLean.derivation_of_sem: good_scoped, simulate
KicsLean.earlier_answer_covers: good_scoped, children_ws
KicsLean.searchAt_answers_good: good_scoped, children_ws
KicsLean.searchAt_complete: good_scoped, simulate
KicsLean.searchAt_complete_of_finite: good_scoped, simulate
KicsLean.searchAt_has_instance: good_scoped, children_ws, has_instance
KicsLean.searchAt_wellScoped: children_ws
KicsLean.sem_of_derivation: good_scoped
KicsLean.suppressed_covers: good_scoped, children_ws
KicsLean.theoremE: good_scoped, simulate
-/
#guard_msgs in
#eval do
  let ls ← census
  logInfo m!"{ls.length} theorems\n{"\n".intercalate ls}"
/--
info: [("good_scoped", 41), ("children_ws", 38), ("simulate", 24), ("has_instance", 9)]
-/
#guard_msgs in #eval tally

end Cleap.Bridge.B7BindingSearch
