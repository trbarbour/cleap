import Cleap.Bridge.M211Each
import Cleap.Bridge.NegFind

/-!
# Cleap.Bridge.M211Repair: how an input has to change where names have unknowns of their own (step M211, an experiment)

doc/TASK-LEAN-AFTER-1570.md M211; doc/reports/REPORT-M211.md. `#logic_neg_find` reads a query a second time, with the unknowns, guards and choices of its names in front (step M202A). `(changing := x)` doesn't, so it says there "how it has to change isn't read for this query". `#m211_find` is the same command with two changes:

* **The second reading is `M211Each.each`**, for the plain reply and for the change: each alternative is written out first, and gets in front what it needs itself.
* **The change is read a second time too** (`request?`), if the first reading leaves an alternative out and the second one reads more. For one value the guard "the result is this value" (step M188) is put in before that, so the reading is about the query and that guard. **The kernel is asked
  about the query as it was written** (`claim`, by `M211Each.each_reading`): what is moved is only in the evidence.
* **Where the table answered instead, the line is said all the same** (`replyText`): a number that is enough stays right if an alternative isn't read, and that alternative leaves the rest open. If the table hasn't excluded today's number either, the line says that first.

`#m211_find` is private. No public command uses this.
-/

namespace Cleap.Bridge.M211Repair

open Lean Meta Elab
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M98Source (Side)
open Cleap.Bridge.M92Joint (Limits)
open Cleap.Bridge.M198Seek (Request Sought Changed changed)
open Cleap.Bridge.M180Nearest (Refusal)
open Cleap.Bridge.M198Gaps (Parts parts?)
open Cleap.Bridge.NegFind
open Cleap.Bridge.NegShow (Asked Claim)

/-- **The second reading**: each alternative with what it needs in front, and the proof that the query has the same results. -/
def move (t : Target) : MetaM Target :=
  return { t with body := ← mkAppM ``M211Each.each #[t.body], same := some (← mkAppM ``M211Each.same_each #[← mkAppM ``NegTable.Inp.env #[t.input], t.body]) }

/-- What is read of each alternative with the input open. -/
def readOpen (k : Known) (body : Expr) (i : Nat) : MetaM (List (Option (Nat × List Con))) := do
  let some rows ← read? (List (Option (Nat × List Con))) (← mkAppM ``M180Nearest.openAll #[k.nums, body, mkRawNatLit i]) | throwError "{findCmd}: the guards couldn't be read"
  return rows

/-- **What is asked**, and whether it is of the second reading. `none` where there are too many alternatives, or none is read. It reads as many alternatives as it can, and never fewer than `M198Seek.request?`. -/
def request? (a : Asked) (i : Nat) : MetaM (Option (Request × Bool)) := do
  let t ← Target.of a
  let k ← t.known
  let some value ← read? (Option Nat) k.value | throwError "{findCmd}: the requested value couldn't be read"
  let body ← match value with
    | some m => mkAppM ``M188Fixed.pin #[mkRawNatLit m, t.body]
    | none => pure t.body
  let some n ← read? Nat (← mkAppM ``M178Ways.count #[body]) | throwError "{findCmd}: the query couldn't be read"
  if n > M178Find.maxWays then return none
  let some today ← read? (Option Nat) (← mkAppM ``M171Change.today? #[k.nums, mkRawNatLit i]) | throwError "{findCmd}: the inputs couldn't be read"
  let some today := today | return none
  let first ← readOpen k body i
  let second ← if first.all Option.isSome then pure first else readOpen k (← mkAppM ``M211Each.each #[body]) i
  let better := second.countP Option.isNone < first.countP Option.isNone && (first.zip second).all fun (x, y) => x.isNone || y.isSome
  let rows := if better then second else first
  if rows.all Option.isNone then return none
  return some (⟨t, k, value, body, i, today, fun side => rows.map (·.map fun (n, gs) => ⟨n, gs, today, side⟩)⟩, better)

/-- **The statement about the query as it was written**, also where the evidence is for the second reading. -/
def claim (r : Request) (moved : Bool) (side : Side) (s : Sought) (ps : Parts) : MetaM Claim := do
  let body ← if moved then mkAppM ``M211Each.each #[r.body] else pure r.body
  let got ← mkAppM ``parts? #[r.known.nums, body, mkRawNatLit r.input, toExpr side, toExpr (s.parts.map (·.out)), toExpr s.plan]
  let ok ← mkAppOptM ``Except.ok #[mkConst ``Refusal, none, toExpr ps]
  return { statement := ← mkAppM ``Parts.Means #[← mkAppM ``NegTable.Inp.env #[r.target.input], r.body, mkRawNatLit r.input, toExpr side, toExpr ps]
           proof := ← mkAppM (if moved then ``M211Each.each_reading else ``M198Gaps.parts_reading) #[r.known.proof, ← mkExpectedTypeHint (← mkEqRefl ok) (← mkEq got ok)] }

def change (a : Asked) (i : Nat) (lim : Limits) : MetaM (Option Changed) := do
  let some (r, moved) ← request? a i | return none
  changed r lim (claim r moved)

/-- What the table says of today's number: `true` where it is excluded, `false` where it has what is asked for, and `none` where that is open. -/
def excluded : NegShow.Record → Option Bool
  | .value r => match r.status with
    | .hasResult .. | .certified .. => some false
    | .excluded | .excludedUnknown _ => some true
    | _ => none
  | .any r => match r.status with
    | .hasResult .. => some false
    | .absent _ => some true
    | _ => none

/-- **The reply with the line about input `i`**, also where the table has answered instead of the fast search. A request outside of what the search is for keeps `M198Seek.replyText`'s words. -/
def replyText (a : Asked) (name : String) (i : Nat) (r : Reply) (lim : Limits) : MetaM String := do
  let line (shown : Bool) : MetaM String := return ((← change a i lim).map (·.text name shown)).getD s!"{name}: how it has to change isn't read for this query"
  let said : MetaM String := match r with
    | .direct (.no ..) | .choice (.no _) | .choice (.excluded ..) => line true
    | .direct (.yes ..) | .choice (.yes ..) => return s!"{name}: no change is needed"
    | .table (.outside .supplied) .. | .table (.outside .listing) .. | .table (.outside .input) .. => return s!"{name}: how it has to change is only said where the fast search answers"
    | .table _ _ record => match excluded record with
      | some false => return s!"{name}: no change is needed"
      | x => line x.isSome
  return NegFind.Change.withLine r.text (← said)

/-- `#logic_neg_find` with step M211's second reading. -/
syntax (name := m211Find) "#m211_find " (atomic("(" &"changing" " := ") ident ") ")? term : command

@[command_elab m211Find] def elabM211Find : Command.CommandElab := fun stx => do
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
  Cleap.Meta.Atomic.atomically do
    Command.liftTermElabM do
      let a ← NegShow.ask ⟨stx[2]⟩ `«#m211_find»
      let input ← match stx[1].getArgs with
        | #[_, _, _, x, _] => some <$> withRef x (return (x.getId.eraseMacroScopes.toString, ← Change.named a x.getId))
        | _ => pure none
      match ← respond a (move := move), input with
      | .done r, some (name, i) => logInfo (← replyText a name i r commandLimits)
      | r, _ => r.say findCmd

end Cleap.Bridge.M211Repair
