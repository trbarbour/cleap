import Cleap.Bridge.M81Shown

/-!
# Cleap.Bridge.M100Paths: every way to confirm a displayed reply confirms the same record (step M100, a study)

doc/TASK-LEAN-AFTER-867.md, M100; doc/reports/REPORT-M100.md. A reply is confirmed as a whole, by one equation (step M65), or without its last part, the rule left out, and with evidence that
there is none (step M81). Evidence costs time to find. This module says which choice between these ways is free.

* **One record** (`value_one`, `any_one`): whichever way is taken, only the displayed record can be confirmed. So a choice can't change what is seen, by whatever it is made.
* **No evidence has to be found** (`value_run_iff`, `any_run_iff`): with the evidence `run`, which needs no search beforehand, each displayed record that names no rule is confirmed.
* **A hidden rule** (`value_hidden`, `any_hidden`): where a rule beside the table answers, no evidence confirms any record. Only the whole equation is left.
* **Idle evidence** (`idle_same`): where the rule for sums is in the table, or the system is too large to look at, the check doesn't read the fractions. A search for them is wasted.

**No table and no command reads this module.**
-/

namespace Cleap.Bridge.M100Paths

open Cleap.Source (Ctx Ty Tm Env)
open Cleap.Bridge.NegTable
open Cleap.Bridge.M65Reply
open Cleap.Bridge.M81Shown
open Cleap.Bridge.ValRule (libXV)
open Cleap.Bridge.LeastPoint (system)
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.AnyWitness (leftOut? outcomeLeftOut outcomeAnyLeftOut)

/-- How a record is confirmed. -/
inductive Path where
  /-- By the equation with the whole reply. -/
  | whole
  /-- By the equation without the rule left out, and evidence that there is none. -/
  | parts (w : Evidence)
  deriving DecidableEq, Repr

/-! ## The evidence -/

/-- Running the look again accepts exactly where no rule beside the table answers. -/
theorem run_iff {Γ : Ctx} {c : Ty} {names : List libXV.Root} {ρ : Env Γ} {e : Tm Γ c} : absentOk names ρ e .run = true ↔ leftOut? names ρ e = none :=
  Option.isNone_iff_eq_none

/-- Whether fractions can't matter: the system is too large for the look at other rules, or the rule for sums is in the table. -/
def idle {Γ : Ctx} {c : Ty} (names : List libXV.Root) (ρ : Env Γ) (e : Tm Γ c) : Bool :=
  !decide ((system (numIx ρ) 0 e).1 ≤ 4 ∧ (system (numIx ρ) 0 e).2.length ≤ 8) || names.contains (.inl .freeN)

/-- **Idle evidence**: then any two lists of fractions are accepted alike. -/
theorem idle_same {Γ : Ctx} {c : Ty} {names : List libXV.Root} {ρ : Env Γ} {e : Tm Γ c} (h : idle names ρ e = true) (ps qs : List (Nat × List Nat)) :
    absentOk names ρ e (.fractions ps) = absentOk names ρ e (.fractions qs) := by
  unfold absentOk; dsimp only
  cases (Bool.or_eq_true _ _).mp h with
  | inl h => rw [h]; rfl
  | inr h => rw [h]; rfl

section Program

open KicsLean (Program)

variable {Γ : Ctx} {a : Ty} {ck : TableChecker libXV} {q : NegQuery Γ a} {tbl : Table libXV.Root}
  {α β : Type} [KicsLean.NonDet α] [KicsLean.Normalize α] [KicsLean.Semantics α β]
  [KicsLean.Simulates α β] [KicsLean.TermTyping α β] [KicsLean.BranchTerm α β] {P : Program α}

/-! ## What the kernel is asked, for each way -/

def ValueConfirmed {req : Request q.body} {rep : RunReport q.S P} (ans : Answer ck q tbl req β rep) (r : ValueReply) : Path → Prop
  | .whole => valueReply ans = r
  | .parts w => { valueReply ans with leftOut := none } = r ∧ valueRest tbl q req r.status w = true

def AnyConfirmed {req : AnyRequest q.body} {rep : RunReport q.S P} (ans : AnyAnswer ck q tbl req β rep) (r : AnyReply a) : Path → Prop
  | .whole => anyReply ans = r
  | .parts w => { anyReply ans with leftOut := none } = r ∧ anyRest tbl q req r.status r.detail w = true

/-- **Each way gives the equation with the displayed record.** -/
theorem ValueConfirmed.shown {req : Request q.body} {rep : RunReport q.S P} {ans : Answer ck q tbl req β rep} {r : ValueReply} : {p : Path} → ValueConfirmed ans r p → valueReply ans = r
  | .whole, h => h
  | .parts _, h => value_exact h.1 h.2

theorem AnyConfirmed.shown {req : AnyRequest q.body} {rep : RunReport q.S P} {ans : AnyAnswer ck q tbl req β rep} {r : AnyReply a} : {p : Path} → AnyConfirmed ans r p → anyReply ans = r
  | .whole, h => h
  | .parts _, h => any_exact h.1 h.2

/-- **One record**: two ways can't confirm two records. So a choice between them, by any program, changes nothing that is seen. Another true reason is refused by each. -/
theorem value_one {req : Request q.body} {rep : RunReport q.S P} {ans : Answer ck q tbl req β rep} {r s : ValueReply} {p p' : Path}
    (h : ValueConfirmed ans r p) (h' : ValueConfirmed ans s p') : r = s := h.shown.symm.trans h'.shown

theorem any_one {req : AnyRequest q.body} {rep : RunReport q.S P} {ans : AnyAnswer ck q tbl req β rep} {r s : AnyReply a} {p p' : Path}
    (h : AnyConfirmed ans r p) (h' : AnyConfirmed ans s p') : r = s := h.shown.symm.trans h'.shown

/-- **No search beforehand is needed**: `run` confirms just the displayed record, wherever it names no rule. -/
theorem value_run_iff {req : Request q.body} {rep : RunReport q.S P} {ans : Answer ck q tbl req β rep} {r : ValueReply} :
    ValueConfirmed ans r (.parts .run) ↔ valueReply ans = r ∧ r.leftOut = none := by
  constructor
  · exact fun h => ⟨h.shown, by rw [← h.1]⟩
  · intro ⟨h, hl⟩
    subst h
    refine ⟨by rw [← hl], ?_⟩
    unfold valueRest
    cases ho : openValue (valueReply ans).status with
    | false => rfl
    | true =>
      have hl : (if openValue (valueReply ans).status then outcomeLeftOut ans.outcome else none) = none := hl
      rw [ite_eq_left ho] at hl
      exact run_iff.mpr hl

theorem any_run_iff {req : AnyRequest q.body} {rep : RunReport q.S P} {ans : AnyAnswer ck q tbl req β rep} {r : AnyReply a} :
    AnyConfirmed ans r (.parts .run) ↔ anyReply ans = r ∧ r.leftOut = none := by
  constructor
  · exact fun h => ⟨h.shown, by rw [← h.1]⟩
  · intro ⟨h, hl⟩
    subst h
    refine ⟨by rw [← hl], ?_⟩
    unfold anyRest
    cases ho : openAny (anyReply ans).status (anyReply ans).detail with
    | false => rfl
    | true =>
      have hl : (if openAny (anyReply ans).status (anyReply ans).detail then outcomeAnyLeftOut ans.outcome else none) = none := hl
      rw [ite_eq_left ho] at hl
      exact run_iff.mpr hl

/-- **A hidden rule**: where the displayed record names one, no evidence confirms any record. -/
theorem value_hidden {req : Request q.body} {rep : RunReport q.S P} {ans : Answer ck q tbl req β rep} (h : (valueReply ans).leftOut ≠ none) (r : ValueReply) (w : Evidence) :
    ¬ ValueConfirmed ans r (.parts w) := fun hc => h (by rw [hc.shown, ← hc.1])

theorem any_hidden {req : AnyRequest q.body} {rep : RunReport q.S P} {ans : AnyAnswer ck q tbl req β rep} (h : (anyReply ans).leftOut ≠ none) (r : AnyReply a) (w : Evidence) :
    ¬ AnyConfirmed ans r (.parts w) := fun hc => h (by rw [hc.shown, ← hc.1])

end Program

end Cleap.Bridge.M100Paths
