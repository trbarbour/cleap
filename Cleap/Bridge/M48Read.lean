import Cleap.Bridge.M48Reason
import Cleap.Bridge.NegTableGen

/-!
# Cleap.Bridge.M48Read: the refusal of a derivation read off a term (step M48, an experiment)

doc/TASK-LEAN-AFTER-654.md M48; doc/reports/REPORT-M48.md. A command has the check as a term. To name the line and the reason it reduces that term and reads
the result here. **What is read becomes a message and nothing else**: the theorem of such a command comes from the check itself, by the kernel, and where
nothing can be read there is a message less. No command reads this module; the two patches under `scripts/m48` do.
-/

namespace Cleap.Bridge.M48Read

open Lean Meta
open Cleap.Bridge.M23Round (Row Why Refused)
open Cleap.Bridge.NegTableGen (readNat readInt readInts readDepth)

/-- A row as step M23 writes one. -/
def readRow (e : Expr) : MetaM (Option Row) := do
  let e ← withTransparency .all (whnf e)
  unless e.isAppOfArity ``Prod.mk 4 do return none
  let (some cs, some k) := (← readInts readDepth e.appFn!.appArg!, ← readInt e.appArg!) | return none
  return some (cs, k)

/-- A reason. Nothing where the term is none of them. -/
def readWhy (e : Expr) : MetaM (Option Why) := do
  let e ← withTransparency .all (whnf e)
  let .const c _ := e.getAppFn | return none
  let args := e.getAppArgs
  let one {α : Type} (f : Expr → MetaM (Option α)) (k : α → Why) : MetaM (Option Why) := do
    let some x := args[0]? | return none
    return (← f x).map k
  let two {α β : Type} (f : Expr → MetaM (Option α)) (g : Expr → MetaM (Option β)) (k : α → β → Why) : MetaM (Option Why) := do
    let (some x, some y) := (args[0]?, args[1]?) | return none
    let (some x, some y) := (← f x, ← g y) | return none
    return some (k x y)
  match c with
  | ``Why.noRow => one readNat .noRow
  | ``Why.width => two readNat readNat .width
  | ``Why.noUnknown => one readNat .noUnknown
  | ``Why.notEarlier => one readNat .notEarlier
  | ``Why.negative => one readInt .negative
  | ``Why.byZero => return some .byZero
  | ``Why.remainder => two readNat readInt .remainder
  | ``Why.differs => one readRow .differs
  | ``Why.leftover => two readNat readInt .leftover
  | ``Why.holds => one readInt .holds
  | _ => return none

/-- The place with the reason. -/
def readRefused (e : Expr) : MetaM (Option Refused) := do
  let e ← withTransparency .all (whnf e)
  if e.isAppOfArity ``Refused.line 2 then
    let (some i, some w) := (← readNat e.appFn!.appArg!, ← readWhy e.appArg!) | return none
    return some (.line i w)
  if e.isAppOfArity ``Refused.last 1 then return (← readWhy e.appArg!).map .last
  return none

/-- What `checkGuards` or `checkValue` returns at a request, if that is a refusal. -/
def readCheck (e : Expr) : MetaM (Option Refused) := do
  let o ← withTransparency .all (whnf e)
  unless o.isAppOfArity ``Option.some 2 do return none
  readRefused o.appArg!

end Cleap.Bridge.M48Read
