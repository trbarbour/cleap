import Cleap.Bridge.M223Facts

/-!
# Cleap.Bridge.M230Deep: no cut is added twice (step M230, an experiment)

doc/TASK-LEAN-AFTER-1702.md M230; doc/reports/REPORT-M230.md. Each round tries every divisor of every fact again. Step M223 counts all of them as new facts. But a cut that was made before is implied by its own fact, and is not added again.

* `deep H`: how many facts can come from one with coefficients up to `H`, whatever the number of rounds: its cuts, the cuts of these, and so on. Each cut halves the coefficients, rounded up.
* `owed`: how many facts can still come from these facts. `owed_cut`: **a cut that is added pays for itself**: the facts and what is owed together don't grow. `owed_light`: a bound owes nothing, since its coefficient is 1.

**Nothing here is trusted**, and no rule, limit or command reads this module.
-/

namespace Cleap.Bridge.M230Deep

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round hiding find
open Cleap.Bridge.M30Bound (State implied)
open Cleap.Bridge.M46Allow (largest)
open Cleap.Bridge.M223Facts (cut_light)

/-- The facts that come from one with coefficients up to `H`, in at most `k` levels of cuts. -/
def deepBy : (k H : Nat) → Nat
  | 0, _ => 0
  | k + 1, H => if H ≤ 1 then 0 else (H - 1) * (1 + deepBy k ((H + 1) / 2))

/-- **The facts that come from one with coefficients up to `H`**, in any number of rounds. -/
def deep (H : Nat) : Nat := deepBy H H

theorem deepBy_mono : ∀ {k k' H H' : Nat}, k ≤ k' → H ≤ H' → deepBy k H ≤ deepBy k' H'
  | 0, _, _, _, _, _ => Nat.zero_le _
  | k + 1, 0, _, _, h, _ => absurd h (Nat.not_succ_le_zero k)
  | k + 1, k' + 1, H, H', h, h' => by
    unfold deepBy
    by_cases c : H ≤ 1
    · rw [ite_eq_left c]; exact Nat.zero_le _
    · rw [ite_eq_right c, ite_eq_right (by omega)]
      exact Nat.mul_le_mul (by omega) (Nat.add_le_add_left (deepBy_mono (Nat.le_of_succ_le_succ h) (by omega)) 1)

theorem deep_mono {H H' : Nat} (h : H ≤ H') : deep H ≤ deep H' := deepBy_mono h h

/-- Each of the `H - 1` cuts gives a fact and what comes from it. -/
theorem deep_cuts (H : Nat) : (H - 1) * (1 + deep ((H + 1) / 2)) ≤ deep H := by
  by_cases c : H ≤ 1
  · rw [show H - 1 = 0 by omega, Nat.zero_mul]; exact Nat.zero_le _
  · obtain ⟨k, rfl⟩ : ∃ k, H = k + 1 := ⟨H - 1, by omega⟩
    unfold deep
    rw [show deepBy (k + 1) (k + 1) = k * (1 + deepBy k ((k + 1 + 1) / 2)) from ite_eq_right c]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (deepBy_mono (by omega) (Nat.le_refl _)) 1)

/-! ## What is owed -/

/-- What the cut of `r` by `d` can still bring: nothing if the facts imply it. -/
def due (rows : List Row) (r : Row) (d : Nat) : Nat := if rows.any (implied (divide d r)) then 0 else 1 + deep ((largest r + 1) / 2)

/-- What the cuts of `r` can still bring. -/
def dues (rows : List Row) (r : Row) : Nat := ((List.range (largest r - 1)).map fun i => due rows r (i + 2)).sum

/-- **What the cuts of these facts can still bring**, in all rounds to come. -/
def owed (rows : List Row) : Nat := (rows.map (dues rows)).sum

theorem sum_le {α : Type} {f g : α → Nat} : ∀ (l : List α), (∀ a ∈ l, f a ≤ g a) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => Nat.le_refl _
  | a :: l, h => by
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    exact Nat.add_le_add (h a (.head _)) (sum_le l fun b hb => h b (.tail _ hb))

/-- A sum falls by what one of its terms falls. -/
theorem sum_drop {α : Type} {f g : α → Nat} {c : Nat} {a : α} : ∀ (l : List α), (∀ a ∈ l, f a ≤ g a) → a ∈ l → f a + c ≤ g a → (l.map f).sum + c ≤ (l.map g).sum
  | b :: l, h, hm, ha => by
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    cases hm with
    | head => have := sum_le l fun b hb => h b (.tail _ hb); omega
    | tail _ hm => have := sum_drop l (fun b hb => h b (.tail _ hb)) hm ha; have := h b (.head _); omega

theorem sum_const {α : Type} {f : α → Nat} {c : Nat} : ∀ (l : List α), (∀ a ∈ l, f a ≤ c) → (l.map f).sum ≤ l.length * c
  | [], _ => Nat.zero_le _
  | a :: l, h => by
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have := sum_const l fun b hb => h b (.tail _ hb); have := h a (.head _); omega

variable {rows : List Row} {r x : Row} {d : Nat}

theorem due_add (rows xs : List Row) (r : Row) (d : Nat) : due (rows ++ xs) r d ≤ due rows r d := by
  unfold due
  rw [List.any_append]
  cases rows.any (implied (divide d r)) with
  | true => exact Nat.le_refl _
  | false => rw [ite_eq_right (c := false = true) Bool.false_ne_true]; split; exact Nat.zero_le _; exact Nat.le_refl _

theorem dues_add (rows xs : List Row) (r : Row) : dues (rows ++ xs) r ≤ dues rows r := sum_le _ fun _ _ => due_add ..

theorem dues_le (rows : List Row) (r : Row) : dues rows r ≤ deep (largest r) :=
  Nat.le_trans (sum_const (c := 1 + deep ((largest r + 1) / 2)) _ fun _ _ => by unfold due; split; exact Nat.zero_le _; exact Nat.le_refl _)
    (by rw [List.length_range]; exact deep_cuts _)

/-- **At the start the facts owe what comes from their coefficients.** -/
theorem owed_le (rows : List Row) : owed rows ≤ (rows.map fun r => deep (largest r)).sum := sum_le _ fun _ _ => dues_le ..

theorem owed_append (rows : List Row) (x : Row) : owed (rows ++ [x]) = (rows.map (dues (rows ++ [x]))).sum + dues (rows ++ [x]) x := by
  unfold owed
  rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]

/-- **A fact with no divisor owes nothing**, as the fact of a bound. -/
theorem owed_light (rows : List Row) (h : largest x ≤ 1) : owed (rows ++ [x]) ≤ owed rows := by
  rw [owed_append]
  have h1 : dues (rows ++ [x]) x = 0 := by unfold dues; rw [show largest x - 1 = 0 by omega]; rfl
  have h2 := sum_le rows fun r _ => dues_add rows [x] r
  rw [h1]; exact h2

/-- **A cut that is added pays for itself**, with all that can come from it. -/
theorem owed_cut (hr : r ∈ rows) (h1 : 1 < d) (h2 : d ≤ largest r) (new : rows.any (implied (divide d r)) = false) : owed (rows ++ [divide d r]) + 1 ≤ owed rows := by
  rw [owed_append]
  have half : dues (rows ++ [divide d r]) (divide d r) ≤ deep ((largest r + 1) / 2) := Nat.le_trans (dues_le ..) (deep_mono (cut_light h1 (Nat.le_refl _)))
  have drop : dues (rows ++ [divide d r]) r + (1 + deep ((largest r + 1) / 2)) ≤ dues rows r := by
    refine sum_drop (a := d - 2) _ (fun _ _ => due_add ..) (List.mem_range.mpr (by omega)) ?_
    rw [show d - 2 + 2 = d by omega]
    unfold due
    rw [List.any_append, new, show [divide d r].any (implied (divide d r)) = true by rw [List.any_cons, M80Search.implied_self]; rfl]
    exact Nat.le_of_eq (Nat.zero_add _)
  have : (rows.map (dues (rows ++ [divide d r]))).sum + _ ≤ (rows.map (dues rows)).sum := sum_drop rows (fun s _ => dues_add rows [divide d r] s) hr drop
  show _ ≤ (rows.map (dues rows)).sum
  omega

end Cleap.Bridge.M230Deep
