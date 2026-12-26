import Cleap.Bridge.M65Reply
import Cleap.Bridge.M67Miss
import Cleap.Bridge.NegTableGen

/-!
# Cleap.Bridge.M81Shown: when two replies show the same, and a short proof that a reply is the displayed one (step M81, a study)

doc/TASK-LEAN-AFTER-754.md, M81; doc/reports/REPORT-M81.md. Step M65 confirms a whole reply by one equation. Its variant `core` leaves open whether another rule would
have answered, so it accepts a record that hides such a rule. This module says what must be fixed, and how to fix it without running that rule's search again.

* **The message** is a function of the record: `valueText`, `anyText`. `SameShown` is the weakest equality that keeps the message and each claim; it follows from an
  equation of what is read (`same_of_view`). `core_hides`: the record without the rule left out doesn't determine the message.
* **The rule left out**: `absentOk` is evidence that there is none. Fractions that satisfy all guards stand for the search for a sum (step M67); where there are none, the look is run again. Where the status is an answer, nothing is
  looked for and nothing has to be shown.
* **The displayed record** (`value_exact`, `any_exact`): the equation of `core` and that evidence give the equation with the whole reply. Nothing is left open.

**No table and no command reads this module.**
-/

namespace Cleap.Bridge.M81Shown

open Cleap.Source (Ctx Ty Tm Val Env)
open Cleap.Bridge.NegTable
open Cleap.Bridge.M65Reply
open Cleap.Bridge.ValRule (libXV Reason)
open Cleap.Bridge.Diff (Edge)
open Cleap.Bridge.LeastPoint (Row system)
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.AnyWitness (Why leftOut? outcomeLeftOut outcomeAnyLeftOut)
open Cleap.Bridge.LineMember
open Cleap.Bridge.AbsCases (RootX pairProposer findAtXS)
open Cleap.Bridge.M67Miss (sumOk sum_find)
open KicsLean.Graph (CutEvent)

/-! ## The message, as a function of the record -/

/-- The private unknowns' names, outermost first, as many as a tree's numbers. -/
def treeNames (ops : List String) : List Row → List String
  | .split _ _ _ _ us :: _ => (ops.take us.length).reverse
  | _ => []

/-- As the command writes them. -/
def cutsText (cs : List CutEvent) : String :=
  if cs.isEmpty then "none" else ", ".intercalate (cs.map renderCut)

/-- The alternatives' lines, with their certificates. -/
def linesText (ops : List String) (cs : List ValRule.LineCert) (ls : List (List Bool × Nat × Option Reason × List Edge)) : String :=
  "\n".intercalate ((ls.zip cs).zipIdx.map fun (((p, k, r, es), c), i) =>
    let names := NegTableGen.lineNames ops k
    NegTableGen.lineText (i + 1) p names c (r.map (·.render names)) es)

/-- The text of a detail, after a line break; nothing where there is none. `ops` are the operands' names, innermost first. -/
def valueDetailText (ops : List String) (st : Status libXV.Cert libXV.Root) : ValueDetail → String
  | .nothing => ""
  | .path i n p => s!"\nthe result is alternative {i} of {n} ({pathText p})"
  | .reason r => s!"\nreason: {r.render ops}"
  | .lines ls => match st with
    | .certified (.inr (.alternatives cs)) _ => s!"\nreason: each of the {cs.length} alternatives excludes it:\n{linesText ops cs ls}"
    | _ => ""
  | .cycle es => s!"\nreason: the guards contradict one another: {Diff.cycleText ops es}"
  | .tree rows => match st with
    | .certified (.inr (.guardsTree ss)) _ => s!"\nreason: every case is refuted:\n{NegTableGen.treeRowsText (treeNames ops rows) ss.length rows}"
    | _ => ""
  | .valueTree rows => match st with
    | .certified (.inr (.valueTree ss)) _ =>
      s!"\nreason: with the value for the result, every case is refuted:\n{NegTableGen.treeRowsText (treeNames ops rows) ss.length rows}"
    | _ => ""
  | .undecided i (some u) => s!"\nreason: alternative {i} is {u.render}"
  | .undecided i none => s!"\nreason: alternative {i} is undecided"
  | .unread u => s!"\nreason: {u.render}"

/-- The names for the numbers in a missing answer. -/
def whyNames (ops : List String) : Why → List String
  | .clash _ us => (ops.take us.length).reverse
  | .shared w _ => (ops.take (AnyWitness.openReached w).length).reverse
  | .cycle _ => ops.reverse
  | _ => []

def anyDetailText {a : Ty} (ops : List String) (st : AnyStatus libXV.Cert libXV.Root (Val a)) : AnyDetail → String
  | .nothing => ""
  | .cycles ls => match st with
    | .absent (.inr (.alternatives cs)) =>
      s!"\nreason: none of the {cs.length} alternatives has a result:\n{linesText ops cs (ls.map fun (p, k, es) => (p, k, none, es))}"
    | _ => ""
  | .cycle es => s!"\nreason: the guards contradict one another: {Diff.cycleText ops es}"
  | .tree rows => match st with
    | .absent (.inr (.guardsTree ss)) => s!"\nreason: every case is refuted:\n{NegTableGen.treeRowsText (treeNames ops rows) ss.length rows}"
    | _ => ""
  | .lineWhy i w => match w with
    | .clash .. | .cycle .. | .tree _ =>
      "\nreason: no result: on every alternative the guards clash; the rule alternatives, which certifies this, is not in the table"
    | w => s!"\nreason: alternative {i} is {w.render []}"
  | .why w => s!"\nreason: {w.render (whyNames ops w)}"

def leftOutLine : Option RootX → String
  | none => ""
  | some r => s!"\nbeside the table: {AnyWitness.leftOutText r.label}"

/-- **The message of `#logic_neg_show`**, from the record. -/
def valueText (ops : List String) (r : ValueReply) : String :=
  let privs := match r.status with
    | .hasResult _ us => (ops.take us.length).reverse
    | _ => []
  s!"{r.status.render libXV r.names privs}{valueDetailText ops r.status r.detail}{leftOutLine r.leftOut}\ncuts of the round, beside the outcome: {cutsText r.cuts}"

def anyText {a : Ty} (ops : List String) (r : AnyReply a) : String :=
  let privs := match r.status with
    | .hasResult _ (.generated (.leastNumbers us)) | .hasResult _ (.generated (.sharedNumbers us)) => (ops.take us.length).reverse
    | _ => match r.detail with
      | .why w => whyNames ops w
      | _ => []
  s!"{r.status.render libXV r.names valText privs}{anyDetailText ops r.status r.detail}{leftOutLine r.leftOut}\ncuts of the round, beside the outcome: {cutsText r.cuts}"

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

/-- **The message is a function of the view**, and so are the claims. -/
theorem value_factors {ops : List String} (r : ValueReply) : valueText ops r = valueText ops (ofView (view r)) := rfl

theorem any_factors {a : Ty} {ops : List String} (r : AnyReply a) : anyText ops r = anyText ops (ofView (view r)) := rfl

theorem same_of_view {r s : ValueReply} (h : view r = view s) : SameShown valueText r s := by
  refine ⟨fun ops => ?_, ?_⟩
  · exact (value_factors r).trans ((congrArg (fun v => valueText ops (ofView v)) h).trans (value_factors s).symm)
  · exact congrArg (fun v => (v.status, v.cuts, v.leftOut)) h

theorem same_of_view_any {a : Ty} {r s : AnyReply a} (h : view r = view s) : SameShown anyText r s := by
  refine ⟨fun ops => ?_, ?_⟩
  · exact (any_factors r).trans ((congrArg (fun v => anyText ops (ofView v)) h).trans (any_factors s).symm)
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
