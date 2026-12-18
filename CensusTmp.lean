import Cleap
import Cleap.Bridge.Statement
import Cleap.Bridge.PairRoute
open Lean Meta Elab Command

partial def reachPath (env : Environment) (start : Name) (target : Name) : Option (List Name) := Id.run do
  let mut seen : NameSet := {}
  let mut todo : List (Name × List Name) := [(start, [start])]
  while !todo.isEmpty do
    let (n, path) := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    if n == target then return some path.reverse
    let some ci := env.find? n | continue
    for c in ci.getUsedConstantsAsSet do
      unless seen.contains c do todo := todo ++ [(c, c :: path)]
  return none

elab "#reach " a:ident b:ident : command => do
  let env ← getEnv
  match reachPath env a.getId b.getId with
  | some p => logInfo m!"{a.getId} reaches {b.getId}: {p}"
  | none => logInfo m!"{a.getId} does not reach {b.getId}"

#reach Cleap.Bridge.Certified.of_good_typed KicsLean.Completes
#reach Cleap.Bridge.Certified.of_good_typed KicsLean.Agrees
#reach Cleap.Bridge.SourceSound.of_semA KicsLean.Completes
#reach Cleap.Bridge.Correct.of_claims KicsLean.Completes
#reach Cleap.Bridge.coversObs_of_derivation KicsLean.Completes
#reach Cleap.Bridge.PairRoute.covered_of_cmpF KicsLean.Completes
#reach KicsLean.searchIStages_cert KicsLean.Completes
#reach Cleap.Bridge.Correct.toReader KicsLean.Completes
