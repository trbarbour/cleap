import Cleap.Bridge.V34Matrix

/-!
Which functions on production's path ask Lean's elaborator, conversion, reduction, instances or printer (step V34,
item 1). `lake env lean scripts/v34/uses.lean` prints them; `scripts/v34/uses.txt` is the answer at the baseline.

The path is every constant of the project that `PairGen.g3Exception`, the policy's checker and the checker's three
elaborators reach. A function counts for an operation if its own body names it.
-/

open Lean Meta Elab

/-- What is looked for, by what decides there. -/
def watched : List (String × List Name) := [
  ("elaborates", [``Term.elabTerm, ``Term.elabTermEnsuringType, ``Term.exprToSyntax]),
  ("finds instances", [``mkAppM, ``mkAppOptM, ``synthInstance, ``isClass?, ``mkListLit]),
  ("converts", [``isDefEq, ``Meta.check]),
  ("asks the kernel", [``Kernel.isDefEq, ``Kernel.whnf, ``Lean.addDecl]),
  ("reduces", [``whnf, ``whnfR, ``whnfD, ``reduceMatcher?, ``forallTelescopeReducing, ``lambdaTelescope,
    ``forallTelescope, ``isType, ``isProp]),
  ("unfolds by equation", [``getUnfoldEqnFor?]),
  ("prints", [``ppExpr, ``addMessageContextFull, ``MessageData.toString])]

def roots : List Name := [``Cleap.Meta.PairGen.g3Exception, ``Cleap.Meta.PairGen.G3Policy.checker,
  ``Cleap.Bridge.V24Checker.obligation, ``Cleap.Bridge.V24Checker.written, ``Cleap.Bridge.V24Checker.evidence]

/-- The constants in the body. A `partial` function is opaque, and what it runs is the unsafe definition that Lean keeps
beside it. A constant without a body, such as a type, has none. -/
def body (env : Environment) (n : Name) : Array Name := Id.run do
  let mut out := #[]
  for m in [n, Compiler.mkUnsafeRecName n, n ++ `_unsafe_rec] do
    if let some ci := env.find? m then
      if let some v := Cleap.Meta.valueOrProof? ci then out := out ++ v.getUsedConstants
  return out

#eval show MetaM Unit from do
  let env ← getEnv
  let ours (n : Name) : Bool := match (env.getModuleIdxFor? n).bind (env.header.moduleNames[·]?) with
    | some m => [`Cleap, `KicsLean].contains m.getRoot
    | none => false
  let mut todo := roots
  let mut seen : NameSet := {}
  let mut fuel := 100000
  while fuel > 0 do
    fuel := fuel - 1
    let n :: rest := todo | break
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    todo := ((body env n).toList.filter fun m => ours m && !seen.contains m) ++ todo
  IO.println s!"{seen.size} constants on the path"
  for n in seen.toList.toArray.qsort (·.toString < ·.toString) do
    let used := body env n
    let found := watched.filterMap fun (what, ops) =>
      let l := ops.filter used.contains
      if l.isEmpty then none else some s!"{what} ({", ".intercalate (l.map (·.getString!))})"
    unless found.isEmpty do IO.println s!"{n}: {"; ".intercalate found}"
