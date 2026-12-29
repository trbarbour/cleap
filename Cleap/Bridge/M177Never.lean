import Cleap.Bridge.M118Lost
import Cleap.Bridge.M177Tree

/-!
# Cleap.Bridge.M177Never: guards that no tree of splits refutes (step M177, an experiment)

doc/TASK-LEAN-AFTER-1314.md M177; doc/reports/REPORT-M177.md. The tables have evidence that divides a bound and rounds it: `2a = 2b + 1` has no solution, since `a - b` would be one half. A leaf only adds rows, and a split only cuts one unknown at a number.
**Where fractions satisfy the guards, however large all the unknowns have to be, no tree of any depth is accepted** (`no_tree`). So such evidence can't become a tree. That isn't a limit of the conversion.
-/

namespace Cleap.Bridge.M177Tree

open Cleap.Bridge.LeastPoint hiding Row places
open Cleap.Bridge.M13Sum (combine sumOk)
open Cleap.Bridge.M34Split (atMost atLeast atLeast_iff)
open Cleap.Bridge.M158Value
open Cleap.Bridge.AbsCases (admits lin2 unit)

/-- The row for numbers `d` times as large. -/
def times (d : Nat) (c : Con) : Con := ⟨c.guard, c.cs, d * c.k⟩

theorem combine_times {n d : Nat} : ∀ {gs : List Con} {ls : List Int}, combine n (gs.map (times d)) ls = (combine n gs ls).map fun s => (s.1, (d : Int) * s.2)
  | [], [] => congrArg (fun k => some (List.replicate n 0, k)) (Int.mul_zero (d : Int)).symm
  | [], _ :: _ | _ :: _, [] => rfl
  | g :: gs, l :: ls => by
    show (match combine n (gs.map (times d)) ls with | none => none | some (A, K) => _) = _
    rw [combine_times]
    conv => rhs; unfold combine
    cases combine n gs ls with
    | none => rfl
    | some q =>
      obtain ⟨A, K⟩ := q
      show (if l = 0 then some (A, d * K) else if admits .le l && g.cs.length == n then some (lin2 l g.cs 1 A, l * (d * g.k) + d * K) else none) = Option.map _ (if l = 0 then _ else if _ then _ else none)
      split
      · rfl
      · split
        · refine congrArg (fun k => some (_, k)) ?_
          show l * (d * g.k) + d * K = d * (l * g.k + K)
          rw [Int.mul_add, Int.mul_left_comm]
        · rfl

theorem sumOk_times {n d : Nat} (hd : 0 < d) {gs : List Con} {ls : List Int} (h : sumOk gs (List.replicate n 0) ls = true) : sumOk (gs.map (times d)) (List.replicate n 0) ls = true := by
  unfold sumOk at h ⊢
  rw [combine_times]
  cases hc : combine (List.replicate n 0).length gs ls with
  | none => rw [hc] at h; cases h
  | some q =>
    obtain ⟨A, K⟩ := q
    rw [hc] at h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    have h2 : 0 < dot A (List.replicate n 0) + K := of_decide_eq_true h2
    refine Bool.and_eq_true_iff.mpr ⟨h1, decide_eq_true ?_⟩
    show 0 < dot A (List.replicate n 0) + d * K
    rw [M118Lost.dot_zeros_right, Int.zero_add] at h2 ⊢
    exact Int.mul_pos (Int.ofNat_lt.mpr hd) h2

/-- **The guards hold at fractions with denominator `d`, with every unknown at least `b`, for every `b`.** The numbers are written `d` times as large. -/
def FarFractions (n : Nat) (gs : List Con) (d : Nat) : Prop := ∀ b : Nat, ∃ y : List Nat, y.length = n ∧ (∀ j, j < n → d * b ≤ y.getD j 0) ∧ ∀ g ∈ gs, dot g.cs y + d * g.k ≤ 0

/-- **Then no tree is accepted.** Going up at each split, the fractions satisfy all that is assumed. -/
theorem no_tree {n d : Nat} {gs : List Con} (hd : 0 < d) (far : FarFractions n gs d) (t : Tree) : treeOk n gs [] t = false := by
  refine Bool.eq_false_iff.mpr fun h => ?_
  have key : ∀ {t : Tree} {as : List Assume} {b : Nat}, treeOk n gs as t = true → (∀ a ∈ as, a.above = true ∧ a.unknown < n ∧ a.k + 1 ≤ b) → False := by
    intro t
    induction t with
    | leaf x =>
      intro as b h ha
      obtain ⟨y, hl, hy, hg⟩ := far b
      refine taken_refutes (sumOk_times hd (Bool.and_eq_true_iff.mp h).2) hl fun i g hi _ => ?_
      obtain ⟨g', hg', rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hi)
      refine decide_eq_true ?_
      show dot g'.cs y + d * g'.k ≤ 0
      rcases List.mem_append.mp hg' with hg' | hg'
      · exact hg g' hg'
      · obtain ⟨a, hm, rfl⟩ := List.mem_map.mp hg'
        obtain ⟨h1, h2, h3⟩ := ha a hm
        unfold Assume.con
        rw [ite_eq_left h1]
        have h4 : d * (a.k + 1) ≤ y.getD a.unknown 0 := Nat.le_trans (Nat.mul_le_mul_left d h3) (hy _ h2)
        show dot (unit n a.unknown (-1)) y + d * ((a.k : Int) + 1) ≤ 0
        rw [M34Split.dot_unit (-1) y h2, show (d : Int) * ((a.k : Int) + 1) = ((d * (a.k + 1) : Nat) : Int) by rw [Int.natCast_mul]; rfl]
        omega
    | split j k b a _ ih =>
      intro as m h ha
      obtain ⟨h1, h3⟩ := Bool.and_eq_true_iff.mp h
      have hj : j < n := of_decide_eq_true (Bool.and_eq_true_iff.mp h1).1
      refine ih (b := Nat.max m (k + 1)) h3 fun c hc => ?_
      rcases List.mem_append.mp hc with hc | hc
      · have := ha c hc; exact ⟨this.1, this.2.1, Nat.le_trans this.2.2 (Nat.le_max_left ..)⟩
      · cases List.mem_singleton.mp hc; exact ⟨rfl, hj, Nat.le_max_right ..⟩
  exact key h (b := 0) nofun

end Cleap.Bridge.M177Tree
