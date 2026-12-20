import Cleap.Meta.Ext

/-!
# Cleap.Bridge.E12Records: where a generated name is recorded (step E12.1, tests)

doc/TASK-E12.md F1. `recordsOf n` lists every record of `n` in `generatedProofExt` and every use record
of it in `generatedUseExt`, each with the module that holds it (imported modules in import order, then
this module); `homeOf n` is the module Lean reports as declaring `n`.
-/

namespace Cleap.Bridge.E12Records

/-- The module Lean reports as declaring `n`: with two identical theorem declarations imported, the
first importer (Lean 4.25's `subsumesInfo`). -/
def homeOf (n : Lean.Name) : Lean.CoreM Lean.Name := do
  let env ← Lean.getEnv
  return (env.getModuleIdxFor? n).bind (env.header.moduleNames[·.toNat]?) |>.getD env.mainModule

/-- Every record and use record of `n`, with the module holding it. -/
def recordsOf (n : Lean.Name) : Lean.CoreM (List (String × Lean.Name)) := do
  let env ← Lean.getEnv
  let mut out : List (String × Lean.Name) := []
  for i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    for x in Cleap.Meta.generatedProofExt.getModuleEntries env i do
      if x == n then out := out ++ [("record", m)]
    for (_, x) in Cleap.Meta.generatedUseExt.getModuleEntries env i do
      if x == n then out := out ++ [("use", m)]
  for x in Cleap.Meta.generatedProofExt.getEntries env do
    if x == n then out := out ++ [("record", env.mainModule)]
  for (_, x) in Cleap.Meta.generatedUseExt.getEntries env do
    if x == n then out := out ++ [("use", env.mainModule)]
  return out

end Cleap.Bridge.E12Records
