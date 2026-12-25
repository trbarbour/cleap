import Cleap.Bridge.M21Point
import Cleap.Bridge.M7Any

/-!
# Cleap.Bridge.M26Answer: a checked result where no value was asked for (step M26, an experiment)

doc/TASK-LEAN-AFTER-526.md M26; doc/reports/REPORT-M26.md. Step M21 asks whether one given value is a result. Here the request is "any
result": the search reads the guards alone, and **the value is recovered** by evaluating the term at the numbers that it finds.

**No rule and no table reads this module.**

* `answer?`: numbers from anywhere, checked on the original term. What comes back is an `Answer`: the value, that it is total, and its
  derivation. Otherwise it is the reason of the refusal.
* `Evaluable`: the grammar in which nothing is missing between the rows and the term. `answer?_of_rows`, `result_iff_rows`. It is wider than
  the grammar of step M21: the result may be any sum of numbers. `M26Tests` has the two ways to be outside it.
* `seekAny`: the bounded search of step M21 on the guards. **It has no reply that says "no result"**: `seekAny_missed` is all that a miss says.
* `Answer.not_excl`: an answer and an exclusion of the whole request can't both exist. `Answer.witness`: what the public request takes.
-/

namespace Cleap.Bridge.M26Answer

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)
open Cleap.Bridge.LeastPoint
open Cleap.Bridge.NegTable (EnvTotal envIsTotal envIsTotal_iff Reaches Member Inp Witness)
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.AnyWitness (valueAt? valueAt?_sound valueAt?_of_sol sumBody firstFail?)
open Cleap.Bridge.AbsRules (Excl)
open Cleap.Bridge.M21Point (Swept sweep sweep_says Within)

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a}

/-! ## Numbers checked on the term -/

/-- **A checked result of a request for any value.** The environment and the term are in its type. -/
structure Answer (ρ : Env Γ) (e : Tm Γ a) where
  value : Val a
  total : Total value
  member : Member ρ e value

/-- Why numbers give no answer. Guards are counted from 1. -/
inductive Refusal where
  | length (needed supplied : Nat)
  | guard (number : Nat)
  /-- The guards hold, and the result isn't evaluated: it isn't a sum of numbers. -/
  | unread
  deriving DecidableEq, Repr

/-- The reason, where the numbers aren't accepted. -/
def reason (ρ : Env Γ) (e : Tm Γ a) (y : List Nat) : Refusal :=
  let n := (system (numIx ρ) 0 e).1
  if y.length ≠ n then .length n y.length
  else match firstFail? y.reverse ρ e with
    | some g => .guard g
    | none => .unread

/-- **The check.** The numbers are in the order of the rows, innermost binder first. Every guard and the result are evaluated in the term, so no fact
about the search or the rows is a premise. -/
def answer? (ρ : Env Γ) (e : Tm Γ a) (y : List Nat) : Except Refusal (Answer ρ e) :=
  match h : valueAt? y.reverse ρ e with
  | some v => .ok ⟨v, (valueAt?_sound h).1, { unknowns := y.reverse, reach := (valueAt?_sound h).2 }⟩
  | none => .error (reason ρ e y)

/-- The recovered value and the numbers, outermost binder first, for tests and messages. -/
def Answer.shown (x : Answer ρ e) : Option Nat × List Nat := (x.value.num?, x.member.unknowns)

/-- **What an answer establishes.** -/
theorem Answer.derives (x : Answer ρ e) : Derives ρ e x.value := x.member.reach.derives

/-- **An answer and an exclusion of every value can't both exist.** So a list of answers and a list of exclusions share no request. -/
theorem Answer.not_excl (x : Answer ρ e) : ¬ Excl ρ e := fun h => h x.value x.total x.derives

/-- An answer at an input is a witness of the public request for any result, which takes one that was supplied. -/
def Answer.witness {body : Tm Γ a} {input : Inp Γ} (x : Answer (Inp.env input) body) : Witness body input :=
  ⟨x.value, x.total, x.derives⟩

/-- What evaluates is accepted, with that value. -/
theorem answer?_ok {y : List Nat} {v : Val a} (h : valueAt? y.reverse ρ e = some v) :
    ∃ x, answer? ρ e y = .ok x ∧ x.value = v ∧ x.member.unknowns = y.reverse := by
  unfold answer?
  split
  · rename_i h'; rw [h] at h'; cases h'; exact ⟨_, rfl, rfl, rfl⟩
  · rename_i h'; rw [h] at h'; cases h'

/-! ## The grammar -/

/-- **The grammar**: every public value is total, and the term is `let x := free; … guard &> … result`, where the result is a sum of numbers.
Nothing is asked of a value. -/
def Evaluable (ρ : Env Γ) (e : Tm Γ a) : Bool := envIsTotal ρ && sumBody e

/-- **In the grammar the rows are enough**: numbers that satisfy the guards' rows are accepted. Where the equation of the result is read, it gives
the recovered value. -/
theorem answer?_of_rows (h : Evaluable ρ e = true) {y : List Nat} (hl : y.length = (system (numIx ρ) 0 e).1)
    (hy : Sol (system (numIx ρ) 0 e).2 y) : ∃ x, answer? ρ e y = .ok x ∧ x.member.unknowns = y.reverse ∧
      ∀ cs k, equation (numIx ρ) 0 e = some (cs, k) → ∃ m : Nat, x.value.num? = some m ∧ dot cs y + k = m := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  have h0 : nums 0 ρ = [] := by cases ρ <;> rfl
  have hr : y.reverse.reverse ++ nums 0 ρ = y := by rw [List.reverse_reverse, h0, List.append_nil]
  obtain ⟨v, hv, hq⟩ := valueAt?_of_sol (us := y.reverse) (Under.zero ρ) ((envIsTotal_iff ρ).mp h1) h2
    (by rw [List.length_reverse]; exact hl) (by rw [hr]; exact hy)
  obtain ⟨x, hx, rfl, hu⟩ := answer?_ok hv
  exact ⟨x, hx, hu, fun cs k he => by have := hq cs k he; rwa [hr] at this⟩

/-- **In the grammar a request has a result exactly when some natural numbers satisfy its guards.** From left to right no grammar is needed. -/
theorem result_iff_rows (h : Evaluable ρ e = true) : (∃ v, Total v ∧ Derives ρ e v) ↔
    ∃ y : List Nat, y.length = (system (numIx ρ) 0 e).1 ∧ Sol (system (numIx ρ) 0 e).2 y :=
  ⟨fun ⟨_, hv, hd⟩ => system_sol (Under.zero ρ) hv hd,
    fun ⟨_, hl, hy⟩ => let ⟨x, _⟩ := answer?_of_rows h hl hy; ⟨x.value, x.total, x.derives⟩⟩

/-! ## The search -/

/-- **The bounded search of step M21 on the guards alone**, in the grammar. No row states a value. -/
def seekAny (sides : List Nat) (work : Nat) (ρ : Env Γ) (e : Tm Γ a) : Option Swept :=
  if Evaluable ρ e then some (sweep (system (numIx ρ) 0 e).1 (system (numIx ρ) 0 e).2 sides none work) else none

theorem seekAny_says {sides : List Nat} {work : Nat} {r : Swept} (h : seekAny sides work ρ e = some r) :
    Evaluable ρ e = true ∧ r.Says (system (numIx ρ) 0 e).1 (system (numIx ρ) 0 e).2 := by
  unfold seekAny at h
  split at h
  · rename_i hr; cases h; exact ⟨hr, sweep_says nofun⟩
  · cases h

/-- **Everything that the search finds is an answer of the term.** -/
theorem seekAny_answer {sides : List Nat} {work B l : Nat} {y : List Nat} (h : seekAny sides work ρ e = some (.found B y l)) :
    ∃ x, answer? ρ e y = .ok x ∧ x.member.unknowns = y.reverse :=
  let ⟨hr, hs⟩ := seekAny_says h
  let ⟨x, hx, hu, _⟩ := answer?_of_rows hr hs.1 hs.2.2.1
  ⟨x, hx, hu⟩

/-- **All that a miss or a stop says**: a result, if there is one, needs a number beyond the last side that was cleared. It is no evidence that there
is none. -/
theorem seekAny_missed {sides : List Nat} {work B : Nat} {r : Swept} (h : seekAny sides work ρ e = some r)
    (hr : (∃ l, r = .missed (some B) l) ∨ ∃ C, r = .spent (some B) C) {v : Val a} (hv : Total v) (hd : Derives ρ e v) :
    ∃ y : List Nat, y.length = (system (numIx ρ) 0 e).1 ∧ Sol (system (numIx ρ) 0 e).2 y ∧ ¬ Within B y := by
  have hs := (seekAny_says h).2
  obtain ⟨y, hl, hy⟩ := system_sol (Under.zero ρ) hv hd
  refine ⟨y, hl, hy, fun hw => ?_⟩
  rcases hr with ⟨l, rfl⟩ | ⟨C, rfl⟩ <;> exact hs B rfl y hl hw hy

end Cleap.Bridge.M26Answer
