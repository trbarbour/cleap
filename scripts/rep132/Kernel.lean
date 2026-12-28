import Cleap.Tests.REP132Runs

/-!
# The kernel checks the environments with five runs (step REP132)

Not a part of the build, since it takes some minutes. From the root of the repository: `lake build
Cleap.Tests.REP132Runs`, then `lake env lean scripts/rep132/Kernel.lean`. Results in doc/reports/REPORT-REP132.md.
-/

open Cleap.Tests.REP132Runs
open Cleap.Trace.Obs.FieldsEnv.Nine (Most Settles₂)

/-- The two that are left. -/
def last : List (Nat × List Nat) := [(5, [0, 1, 2, 0, 1]), (8, [0, 1, 2, 0, 1])]

/-- The part of the list from `n` on. The kernel takes four at a time, to stay within the memory. -/
def part (n : Nat) : Bool := ((open64.drop n).take 4).all fun a =>
  decide (a ∈ last) || decide (Settles₂ (env (of a.1 a.2)) scales)

theorem part0 : part 0 = true := by decide +kernel
theorem part4 : part 4 = true := by decide +kernel
theorem part8 : part 8 = true := by decide +kernel
theorem part12 : part 12 = true := by decide +kernel
theorem part16 : part 16 = true := by decide +kernel
theorem part20 : part 20 = true := by decide +kernel
theorem part24 : part 24 = true := by decide +kernel
theorem part28 : part 28 = true := by decide +kernel
theorem part32 : part 32 = true := by decide +kernel
theorem part36 : part 36 = true := by decide +kernel
theorem part40 : part 40 = true := by decide +kernel
theorem part44 : part 44 = true := by decide +kernel
theorem part48 : part 48 = true := by decide +kernel
theorem part52 : part 52 = true := by decide +kernel
theorem part56 : part 56 = true := by decide +kernel
theorem part60 : part 60 = true := by decide +kernel

theorem parts {α : Type} {f : α → Bool} : ∀ (k : Nat) (l : List α), l.length ≤ 4 * k →
    (∀ i < k, ((l.drop (4 * i)).take 4).all f = true) → l.all f = true
  | 0, l, h, _ => by
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp h)]; rfl
  | k + 1, l, h, p => by
    have a := p 0 (Nat.succ_pos k)
    have b := parts k (l.drop 4) (by rw [List.length_drop]; omega) fun i hi => by
      have := p (i + 1) (Nat.succ_lt_succ hi)
      rw [List.drop_drop]
      rwa [show 4 * (i + 1) = 4 + 4 * i by omega] at this
    rw [← List.take_append_drop 4 l, List.all_append, b, Bool.and_true]
    exact a

/-- **Of the 64 environments that step REP122 leaves open, all but two are of a kind for which nine tests are proved to
do.** -/
theorem settled : ∀ a ∈ open64, a ∈ last ∨ Most (env (of a.1 a.2)) := fun a ha => by
  have all := parts 16 open64 (by decide) (fun
    | 0, _ => part0
    | 1, _ => part4
    | 2, _ => part8
    | 3, _ => part12
    | 4, _ => part16
    | 5, _ => part20
    | 6, _ => part24
    | 7, _ => part28
    | 8, _ => part32
    | 9, _ => part36
    | 10, _ => part40
    | 11, _ => part44
    | 12, _ => part48
    | 13, _ => part52
    | 14, _ => part56
    | 15, _ => part60
    | n + 16, h => absurd h (Nat.not_lt.mpr (Nat.le_add_left 16 n)))
  exact (Bool.or_eq_true_iff.mp (List.all_eq_true.mp all a ha)).imp of_decide_eq_true
    fun h => .inr ⟨scales, of_decide_eq_true h⟩

/-- info: 'settled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms settled
