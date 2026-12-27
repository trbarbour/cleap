import Lean

/-! Which of the names of `Token.lean` and `Leak.lean` the file in `M127_OLEAN` has. -/
open Lean

#eval show CoreM Unit from do
  let some path ← IO.getEnv "M127_OLEAN" | throwError "M127_OLEAN isn't set"
  let (d, _) ← readModuleData path
  logInfo s!"in the module's file: {[`before, `left, `left_isolated, `after].filter d.constNames.contains}"
