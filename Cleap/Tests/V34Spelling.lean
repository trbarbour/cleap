import Cleap.Bridge.V34Matrix

/-!
# Cleap.Tests.V34Spelling: theorems that say the same of one unit in other words (step V34)

doc/TASK-LEAN-PARALLEL-501.md, V34 items 2 and 3. Test module. The kernel takes each statement for the expected one. The
names of variables, and whether they are explicit, count for nothing. Everything else is refused as evidence: metadata,
an eta-expansion and a redex change no meaning, so these three refusals are stricter than they need to be.
-/

namespace Cleap.Tests.V34Spelling

open Lean Meta
open Cleap.Bridge
open Cleap.Bridge.V34Matrix

/-- One theorem about `honest`, proved by its evidence and registered: whether its statement is the expected one letter
for letter, by Lean's conversion and by the kernel's, and what production's checker and the repaired validator say of
it as evidence. The kernel takes each, or this fails. -/
def spelled (what : String) (n : Name) (type : Expr) : MetaM Unit := withoutModifyingEnv do
  let u := V34Unit.subject `honest
  let n := `Cleap.Tests.V34Spelling ++ n
  withOptions (Elab.async.set · false) do
    addDecl (.thmDecl { name := n, levelParams := [], type, value := mkConst (u.unit ++ `occObl) })
  Cleap.Meta.recordGeneratedProofs #[n]
  let t : Trial := { name := what, unit := u, thm := n }
  let kernel ← ofExceptKernelException (Kernel.isDefEq (← getEnv) {} type (expected u))
  logInfo m!"{what}\n  literal: {yes (type == expected u)}, converts: {yes (← isDefEq type (expected u))}, kernel: {
    yes kernel}\n  current: {(← V31Check.current u n).text}\n  both, fixed statement: {(← onFixed t).text}"

/-- The expected statement with its fuel function changed. -/
def withFuel (f : Expr → Expr) : Expr := (expected (V34Unit.subject `honest)).replace fun e =>
  if e.isAppOfArity (`Cleap.Bridge.V34Unit.honest.L) 2 then some (f e) else none

/--
info: as it is
  literal: yes, converts: yes, kernel: yes
  current: accepted, sites 0 1r 2r
  both, fixed statement: accepted, sites 0 1r 2r
---
info: other names, and explicit
  literal: yes, converts: yes, kernel: yes
  current: accepted, sites 0 1r 2r
  both, fixed statement: accepted, sites 0 1r 2r
---
info: metadata
  literal: no, converts: yes, kernel: yes
  current: refused by the evidence: `Cleap.Tests.V34Spelling.noted` has another type than this unit's
  both, fixed statement: refused by the evidence: `Cleap.Tests.V34Spelling.noted` has another type than this unit's
---
info: a fuel function with its fuel bound
  literal: no, converts: yes, kernel: yes
  current: refused by the evidence: `Cleap.Tests.V34Spelling.eta` has another type than this unit's
  both, fixed statement: refused by the evidence: `Cleap.Tests.V34Spelling.eta` has another type than this unit's
---
info: a redex
  literal: no, converts: yes, kernel: yes
  current: refused by the evidence: `Cleap.Tests.V34Spelling.redex` has another type than this unit's
  both, fixed statement: refused by the evidence: `Cleap.Tests.V34Spelling.redex` has another type than this unit's
-/
#guard_msgs in
#eval show MetaM Unit from do
  let e := expected (V34Unit.subject `honest)
  spelled "as it is" `same e
  let .forallE _ d (.forallE _ i b _) _ := e | throwError "the statement's form"
  spelled "other names, and explicit" `named (.forallE `β d (.forallE `j i b .default) .default)
  spelled "metadata" `noted (.mdata (KVMap.empty.setBool `noted true) e)
  spelled "a fuel function with its fuel bound" `eta <| withFuel fun e =>
    .lam `n (mkConst ``Nat) (.app (e.liftLooseBVars 0 1) (.bvar 0)) .default
  spelled "a redex" `redex <| withFuel fun e =>
    .app (.lam `x (mkConst ``Nat) (e.liftLooseBVars 0 1) .default) (mkConst ``Nat.zero)

end Cleap.Tests.V34Spelling
