import Cleap.Bridge.M65Reply
import Cleap.Bridge.M67Miss

/-!
# Cleap.Bridge.M81Shown: when two replies show the same, and a short proof that a reply is the displayed one (step M81)

doc/TASK-LEAN-AFTER-754.md, M81; doc/reports/REPORT-M81.md. Step M65 confirms a whole reply by one equation. Its variant `core` leaves open whether another rule would
have answered, so it accepts a record that hides such a rule. This module says what must be fixed, and how to fix it without running that rule's search again.

* **The message** is a function of the record. `SameShown` is the weakest equality that keeps the message and each claim; it follows from an equation of what is read
  (`same_of_view`). `core_hides`: the record without the rule left out doesn't determine what is claimed. The texts themselves are in `scripts/m81/Factor.lean`: Lean's functions on strings
  use the axiom of choice, so no theorem here names them.
* **The rule left out**: `absentOk` is evidence that there is none. Fractions that satisfy all guards stand for the search for a sum (step M67); where there are none, the look is run again. Where the status is an answer, nothing is
  looked for and nothing has to be shown.
* **The displayed record** (`value_exact`, `any_exact`): the equation of `core` and that evidence give the equation with the whole reply. Nothing is left open.

`#logic_neg_show` confirms a reply by these two theorems (step M81A, `NegShow`). No table reads this module.
-/

namespace Cleap.Bridge.M81Shown

open Cleap.Source (Ctx Ty Tm Val Env)
open Cleap.Bridge.NegTable
open Cleap.Bridge.M65Reply
open Cleap.Bridge.ValRule (libXV)
open Cleap.Bridge.LeastPoint (system)
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.AnyWitness (leftOut? outcomeLeftOut outcomeAnyLeftOut)
open Cleap.Bridge.AbsCases (RootX pairProposer findAtXS)
open Cleap.Bridge.M67Miss (sumOk sum_find)
open KicsLean.Graph (CutEvent)

/-! ## When two replies show the same -/

/-- **What a record claims beside its words**: the status, whose claim about the request is `ValueSays`, the cuts of the round, and the rule left out. -/
abbrev Claims (S : Type) : Type := S × List CutEvent × Option RootX

def claims {S D : Type} (r : Reply S D) : Claims S := (r.status, r.cuts, r.leftOut)

/-- **The same message for all names, and the same claims.** By definition no weaker relation has both. -/
def SameShown {S D : Type} (text : List String → Reply S D → String) (r s : Reply S D) : Prop := (∀ ops, text ops r = text ops s) ∧ claims r = claims s

/-- **What the message is made from**: all but the number of the round. -/
structure View (S D : Type) where
  names : List libXV.Root
  cuts : List CutEvent
  status : S
  detail : D
  leftOut : Option RootX

def view {S D : Type} (r : Reply S D) : View S D := ⟨r.names, r.cuts, r.status, r.detail, r.leftOut⟩

/-- A record with this view. Its round is a guess. -/
def ofView {S D : Type} (v : View S D) : Reply S D := ⟨0, v.names, v.cuts, v.status, v.detail, v.leftOut⟩

/-- **A text that is made from the view**: it doesn't show the number of the round. The texts of `#logic_neg_show` are such, by `rfl` (`scripts/m81/Factor.lean`). -/
def Factors {S D : Type} (text : List String → Reply S D → String) : Prop := ∀ ops r, text ops r = text ops (ofView (view r))

/-- **An equal view is enough**, for the message and for the claims. -/
theorem same_of_view {S D : Type} {text : List String → Reply S D → String} (ht : Factors text) {r s : Reply S D} (h : view r = view s) : SameShown text r s := by
  refine ⟨fun ops => ?_, ?_⟩
  · exact (ht ops r).trans ((congrArg (fun v => text ops (ofView v)) h).trans (ht ops s).symm)
  · exact congrArg (fun v => (v.status, v.cuts, v.leftOut)) h

/-- The part of the view that `core` fixes. -/
def core {S D : Type} (r : Reply S D) : View S D := { view r with leftOut := none }

/-- **`core` doesn't determine what is shown**: a record that hides the rule left out has the same core and other claims. So the message is no function of it. -/
theorem core_hides {S D : Type} {text : List String → Reply S D → String} (r : Reply S D) {x : RootX} (h : r.leftOut = some x) :
    core r = core { r with leftOut := none } ∧ ¬ SameShown text r { r with leftOut := none } := by
  refine ⟨rfl, fun hs => ?_⟩
  have := congrArg (fun c : Claims S => c.2.2) hs.2
  simp only [claims, h] at this
  cases this

/-! ## No rule left out -/

/-- How it is shown that no rule beside the table answers. -/
inductive Evidence where
  /-- Fractions that satisfy the guards, `(divisor, numbers)` for each number of unknowns: so no sum of the guards refutes them. -/
  | fractions (ps : List (Nat × List Nat))
  /-- The look at the other rules, run again. For guards that no fractions satisfy, though the search for a sum misses it. -/
  | run
  deriving DecidableEq, Repr

/-- **The check of the evidence.** With fractions: the system is too large for the look at other rules, or each of the two rules is in the table or finds nothing. The rule for
parities is run, and for the sum the fractions satisfy the guards (`M67Miss.sumOk`). -/
def absentOk {Γ : Ctx} {c : Ty} (names : List libXV.Root) (ρ : Env Γ) (e : Tm Γ c) : Evidence → Bool
  | .run => (leftOut? names ρ e).isNone
  | .fractions ps => !decide ((system (numIx ρ) 0 e).1 ≤ 4 ∧ (system (numIx ρ) 0 e).2.length ≤ 8) ||
    ((names.contains (.inl .parity) || (findAtXS true pairProposer [] .parity ρ e).isNone) && (names.contains (.inl .freeN) || sumOk ρ e ps))

theorem absentOk_none {Γ : Ctx} {c : Ty} {names : List libXV.Root} {ρ : Env Γ} {e : Tm Γ c} {w : Evidence} (h : absentOk names ρ e w = true) :
    leftOut? names ρ e = none := by
  cases w with
  | run => exact Option.isNone_iff_eq_none.mp h
  | fractions ps => ?_
  unfold leftOut?; dsimp only
  split
  · rename_i hs
    unfold absentOk at h; dsimp only at h
    rw [decide_eq_true hs, Bool.not_true, Bool.false_or] at h
    have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    have p : (!names.contains (.inl .parity) && (findAtXS true pairProposer [] .parity ρ e).isSome) = false := by
      cases hn : names.contains (.inl .parity : libXV.Root) with
      | true => rfl
      | false =>
        rw [hn, Bool.false_or] at h1
        rw [Option.isNone_iff_eq_none.mp h1]; rfl
    have q : (!names.contains (.inl .freeN) && (findAtXS true pairProposer [] .freeN ρ e).isSome) = false := by
      cases hn : names.contains (.inl .freeN : libXV.Root) with
      | true => rfl
      | false =>
        rw [hn, Bool.false_or] at h2
        rw [sum_find h2]; rfl
    rw [List.find?_cons_of_neg (by rw [p]; exact Bool.false_ne_true), List.find?_cons_of_neg (by rw [q]; exact Bool.false_ne_true)]; rfl
  · rfl

/-! ## The displayed record -/

section Program

open KicsLean (Program)

variable {Γ : Ctx} {a : Ty} {ck : TableChecker libXV} {q : NegQuery Γ a} {tbl : Table libXV.Root}
  {α β : Type} [KicsLean.NonDet α] [KicsLean.Normalize α] [KicsLean.Semantics α β]
  [KicsLean.Simulates α β] [KicsLean.TermTyping α β] [KicsLean.BranchTerm α β] {P : Program α}

/-- What has to be shown beside `core` where no rule left out is named: nothing beside an answer, else the evidence. -/
def valueRest (tbl : Table libXV.Root) (q : NegQuery Γ a) (req : Request q.body) (st : Status libXV.Cert libXV.Root) (w : Evidence) : Bool :=
  !openValue st || absentOk tbl.names (Inp.env req.input) q.body w

def anyRest (tbl : Table libXV.Root) (q : NegQuery Γ a) (req : AnyRequest q.body) (st : AnyStatus libXV.Cert libXV.Root (Val a)) (d : AnyDetail) (w : Evidence) : Bool :=
  !openAny st d || absentOk tbl.names (Inp.env req.input) q.body w

/-- **`core` and the evidence give the whole displayed record.** -/
theorem value_exact {req : Request q.body} {rep : RunReport q.S P} {ans : Answer ck q tbl req β rep} {r : ValueReply} {w : Evidence}
    (h : { valueReply ans with leftOut := none } = r) (hr : valueRest tbl q req r.status w = true) : valueReply ans = r := by
  subst h
  have hl : (valueReply ans).leftOut = none := by
    unfold valueRest at hr
    show (if openValue ans.outcome.status then outcomeLeftOut ans.outcome else none) = none
    cases ho : openValue ans.outcome.status with
    | false => rfl
    | true =>
      change (!openValue ans.outcome.status || _) = true at hr
      rw [ho, Bool.not_true, Bool.false_or] at hr
      exact absentOk_none hr
  rw [← hl]

theorem any_exact {req : AnyRequest q.body} {rep : RunReport q.S P} {ans : AnyAnswer ck q tbl req β rep} {r : AnyReply a} {w : Evidence}
    (h : { anyReply ans with leftOut := none } = r) (hr : anyRest tbl q req r.status r.detail w = true) : anyReply ans = r := by
  subst h
  have hl : (anyReply ans).leftOut = none := by
    unfold anyRest at hr
    show (if openAny ans.outcome.status (anyDetail ans.outcome ans.outcome.status) then outcomeAnyLeftOut ans.outcome else none) = none
    cases ho : openAny ans.outcome.status (anyDetail ans.outcome ans.outcome.status) with
    | false => rfl
    | true =>
      change (!openAny ans.outcome.status (anyDetail ans.outcome ans.outcome.status) || _) = true at hr
      rw [ho, Bool.not_true, Bool.false_or] at hr
      exact absentOk_none hr
  rw [← hl]

end Program

end Cleap.Bridge.M81Shown
