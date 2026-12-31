import Cleap.Bridge.M197Found

/-!
# Cleap.Bridge.M212Fall: what a failed check costs the table (step M212)

doc/TASK-LEAN-AFTER-1570.md M212; doc/reports/REPORT-M212.md. Since step M197A the check of a found result has an equal part at least, also where its search used up everything. If the check fails all the same, the table gets less than it had before, and an answer that it only just had can be lost. `Cleap.Tests.M212Tests` has such a request.

* `share_le_left`: one check gets at most one equal part more than before.
* `ran_share`: **so all the checks together cost the table at most an equal part for each found result**, whatever comes between them: other searches, their checks, and the second reading of step M202A.

No command reads this module.
-/

namespace Cleap.Bridge.M212Fall

open Cleap.Bridge.M186Policy (remaining)
open Cleap.Bridge.M197Found (Allowance left share)

/-- **One check gets at most one equal part more than with the old rule.** `before` was used when the alternative began, and its search used `gone`. -/
theorem share_le_left (limit before all gone others : Nat) :
    share limit (before + gone) all (remaining limit before all others) gone ≤ left limit (before + gone) all (remaining limit before all others) gone + limit / all := by
  unfold left share remaining
  generalize limit / all = e
  simp only [Nat.max_def]
  repeat' split
  all_goals omega

/-- One alternative of a round of `all`, or the second reading: its search would use `search`, and is over by `over`. If it finds a result whose check fails, `check` has what the check would use and what it is over by. -/
structure Step where
  all : Nat
  search : Nat
  over : Nat
  check : Option (Nat × Nat) := none

/-- What the search uses. -/
def Step.gone (limit : Nat) (s : Step) (used : Nat) : Nat := min s.search (remaining limit used s.all 0) + s.over

/-- What has been used after one. -/
def Step.after (r : Allowance) (limit : Nat) (s : Step) (used : Nat) : Nat :=
  let now := used + s.gone limit used
  match s.check with
  | none => now
  | some (c, o) => now + min c (r limit now s.all (remaining limit used s.all 0) (s.gone limit used)) + o

/-- What the fast way has used when the table is asked. -/
def ran (r : Allowance) (limit : Nat) : List Step → (used : Nat) → Nat
  | [], used => used
  | s :: ss, used => ran r limit ss (s.after r limit used)

/-- An equal part for each found result. -/
def parts (limit : Nat) (ss : List Step) : Nat := (ss.map fun s => if s.check.isSome then limit / s.all else 0).sum

/-- With the old rule, `d` more before a step are at most `d` more after it, and not less. -/
theorem after_later (limit : Nat) (s : Step) (used d : Nat) : s.after left limit used ≤ s.after left limit (used + d) ∧ s.after left limit (used + d) ≤ s.after left limit used + d := by
  unfold Step.after Step.gone left remaining
  generalize limit / s.all = e
  split <;> constructor <;> simp only [Nat.max_def, Nat.min_def] <;> repeat' split
  all_goals omega

theorem ran_later (limit : Nat) : ∀ (ss : List Step) {used now d : Nat}, used ≤ now → now ≤ used + d → ran left limit ss now ≤ ran left limit ss used + d
  | [], _, _, _, _, h => h
  | s :: ss, used, now, d, h0, h => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h0
    have a := after_later limit s used k
    exact ran_later limit ss a.1 (by omega)

/-- A step alone. -/
theorem after_share (limit : Nat) (s : Step) (used : Nat) :
    s.after left limit used ≤ s.after share limit used ∧ s.after share limit used ≤ s.after left limit used + if s.check.isSome then limit / s.all else 0 := by
  have h1 := M197Found.left_le_share limit used s.all (s.gone limit used) 0
  have h2 := share_le_left limit used s.all (s.gone limit used) 0
  unfold Step.after
  cases s.check with
  | none => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | some p =>
    simp only [Option.isSome_some, ite_true]
    -- One goal at a time, since `omega` uses `Classical.choice` for a conjunction.
    constructor <;> omega

/-- **What failed checks cost the table**: at most one equal part for each found result more than with the old rule, whatever stands between them. So an answer that the table had with the old rule can be lost only if it had less than that to spare. -/
theorem ran_share (limit : Nat) : ∀ (ss : List Step) (used : Nat), ran share limit ss used ≤ ran left limit ss used + parts limit ss
  | [], _ => Nat.le_refl _
  | s :: ss, used => by
    have a := after_share limit s used
    have b := ran_share limit ss (s.after share limit used)
    have c := ran_later limit ss a.1 a.2
    simp only [ran, parts, List.map_cons, List.sum_cons] at b ⊢
    omega

end Cleap.Bridge.M212Fall
