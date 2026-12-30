import Cleap.Bridge.REP170Marginals

/-!
# Cleap.Tests.REP170Rows: which marginals determine four rows, and which don't (step REP170)

doc/TASK-LEAN-AFTER-1440.md (#1508), "REP170"; results in doc/reports/REPORT-REP170.md. This module uses
`Cleap.Bridge.REP170Marginals` as another study would.

* **`pairs_fail`**: four rows are not determined by pairs. The rows with an even and with an odd number of ones on three
  features look the same on every two.
* **`sharp`**: the same for every `t`: `2 ^ t` rows that look the same on `t` features and differ.
  `seven_most`: eight rows and triples.
* `repeated`, `constants`: equal rows, and features that are the same in all rows.
* **`client`, `views`**: a client compares four words on six fields with the words that somebody else has found.
* **`swapped`**: two lists of four words with all six fields that agree on every two features. The words differ.
* **`no_rows`**: views that fit together, and no rows have them. Uniqueness doesn't give existence.
-/

namespace Cleap.Tests.REP170

open Cleap.Bridge.REP170Marginals
open Cleap.Trace.Obs.FieldsEnv
open Minority (says)

/-- A row as a list of bits. -/
abbrev bit (r : List Bool) (i : Nat) : Bool := r.getD i false

/-! ## Parity -/

/-- The rows with `n` bits and an even number of ones, or an odd one for `true`. -/
def parity : Nat → Bool → List (List Bool)
  | 0, false => [[]]
  | 0, true => []
  | n + 1, c => (parity n (!c)).map (true :: ·) ++ (parity n c).map (false :: ·)

/-- The row with the bit `i` turned. -/
def flip : Nat → List Bool → List Bool
  | _, [] => []
  | 0, c :: r => (!c) :: r
  | i + 1, c :: r => c :: flip i r

theorem flip_bit : ∀ {i j : Nat} (r : List Bool), j ≠ i → bit (flip i r) j = bit r j
  | _, _, [], _ => by unfold flip; rfl
  | 0, 0, _ :: _, h => absurd rfl h
  | 0, _ + 1, _ :: _, _ => rfl
  | _ + 1, 0, _ :: _, _ => rfl
  | _ + 1, _ + 1, _ :: r, h => flip_bit r fun e => h (congrArg _ e)

/-- Turning a bit makes the even rows the odd ones. -/
theorem flip_parity : ∀ {n i : Nat} (c : Bool), i < n → ((parity n c).map (flip i)).Perm (parity n (!c))
  | n + 1, 0, c, _ => by
    show (((parity n (!c)).map (true :: ·) ++ (parity n c).map (false :: ·)).map (flip 0)).Perm
      ((parity n (!!c)).map (true :: ·) ++ (parity n (!c)).map (false :: ·))
    rw [Bool.not_not, List.map_append, List.map_map, List.map_map]
    exact List.perm_append_comm
  | n + 1, i + 1, c, h => by
    show (((parity n (!c)).map (true :: ·) ++ (parity n c).map (false :: ·)).map (flip (i + 1))).Perm
      ((parity n (!!c)).map (true :: ·) ++ (parity n (!c)).map (false :: ·))
    have go : ∀ (b d : Bool), (((parity n b).map (d :: ·)).map (flip (i + 1))).Perm ((parity n (!b)).map (d :: ·)) :=
      fun b d => by
        have := (flip_parity b (Nat.lt_of_succ_lt_succ h)).map (d :: ·)
        rw [List.map_map] at this ⊢
        exact this
    rw [List.map_append]
    exact (go _ _).append (go _ _)

theorem parity_size : ∀ (n : Nat) (c : Bool), (parity (n + 1) c).length = 2 ^ n
  | 0, true => rfl
  | 0, false => rfl
  | n + 1, c => by
    show ((parity (n + 1) (!c)).map (true :: ·) ++ (parity (n + 1) c).map (false :: ·)).length = _
    rw [List.length_append, List.length_map, List.length_map, parity_size n, parity_size n, Nat.pow_succ, Nat.mul_two]

/-- A row knows its length and its parity. -/
theorem parity_mem : ∀ {n : Nat} {c : Bool} {r : List Bool}, r ∈ parity n c → r.length = n ∧ r.foldr xor false = c
  | 0, false, _, h => by cases List.mem_singleton.mp h; exact ⟨rfl, rfl⟩
  | 0, true, _, h => nomatch h
  | n + 1, c, r, h => by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
      obtain ⟨l, x⟩ := parity_mem hu
      exact ⟨congrArg (· + 1) l, by rw [List.foldr_cons, x, Bool.true_xor, Bool.not_not]⟩
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
      obtain ⟨l, x⟩ := parity_mem hu
      exact ⟨congrArg (· + 1) l, by rw [List.foldr_cons, x, Bool.false_xor]⟩

/-- All bits of a row are the row. -/
theorem bits_all {n : Nat} {c : Bool} : view bit (List.range n) (parity n c) = parity n c := by
  refine (List.map_congr_left fun r hr => ?_).trans (List.map_id _)
  have l := (parity_mem hr).1
  refine List.ext_getElem (by rw [List.length_map, List.length_range]; exact l.symm) fun i h₁ h₂ => ?_
  rw [List.getElem_map, List.getElem_range]
  show r.getD i false = r[i]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (l := r) h₂]
  rfl

/-- A short list leaves out a number. -/
theorem missing : ∀ {n : Nat} {S : List Nat}, S.length < n → ∃ i, i < n ∧ i ∉ S
  | n + 1, S, h => by
    by_cases m : n ∈ S
    · have less : (S.filter fun y => decide (y ≠ n)).length < S.length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨n, m, fun e => (of_decide_eq_true e : n ≠ n) rfl⟩
      obtain ⟨i, hi, no⟩ := missing (n := n) (S := S.filter fun y => decide (y ≠ n)) (by omega)
      exact ⟨i, by omega, fun hS => no (List.mem_filter.mpr ⟨hS, decide_eq_true (by omega)⟩)⟩
    · exact ⟨n, Nat.lt_succ_self n, m⟩

/-- **The bound is sharp for every `t`**: `2 ^ t` rows on `t + 1` features that look the same on every `t`.
They differ. -/
theorem sharp (t : Nat) : (parity (t + 1) false).length = 2 ^ t ∧
    Alike bit bit (List.range (t + 1)) t (parity (t + 1) false) (parity (t + 1) true) ∧
    ¬ Like bit bit (List.range (t + 1)) (parity (t + 1) false) (parity (t + 1) true) := by
  refine ⟨parity_size t false, fun S i _ => ?_, fun h => ?_⟩
  · obtain ⟨j, hj, no⟩ := missing (Nat.lt_succ_of_le i)
    have p := (flip_parity false hj).map fun r => S.map (bit r)
    rw [List.map_map] at p
    refine (List.Perm.of_eq (List.map_congr_left fun r _ => ?_)).trans p
    exact List.map_congr_left fun x hx => (flip_bit r fun e : x = j => no (e ▸ hx)).symm
  · have p : (parity (t + 1) false).Perm (parity (t + 1) true) := by
      have := h
      unfold Like at this
      rwa [bits_all, bits_all] at this
    match e : parity (t + 1) false with
    | [] =>
      have := parity_size t false
      rw [e] at this
      exact absurd this (Nat.ne_of_lt (Nat.two_pow_pos t))
    | r :: _ =>
      have m : r ∈ parity (t + 1) false := e ▸ List.mem_cons_self
      exact nomatch (parity_mem m).2.symm.trans (parity_mem (p.mem_iff.mp m)).2

/-- **Pairs don't determine four rows.** -/
theorem pairs_fail : (parity 3 false).length = 4 ∧ (parity 3 true).length = 4 ∧
    (∀ S ∈ sets 2 [0, 1, 2], Like bit bit S (parity 3 false) (parity 3 true)) ∧
    ¬ Like bit bit [0, 1, 2] (parity 3 false) (parity 3 true) := by decide +kernel

/-- **Triples don't determine eight rows**, so seven is the most in `like_of_triples`. -/
theorem seven_most : (parity 4 false).length = 8 ∧
    (∀ S ∈ sets 3 [0, 1, 2, 3], Like bit bit S (parity 4 false) (parity 4 true)) ∧
    ¬ Like bit bit [0, 1, 2, 3] (parity 4 false) (parity 4 true) := by decide +kernel

/-! ## Equal rows and constant features -/

/-- Four rows, two of them equal. The third feature is there in all rows, and the last one in none. -/
def four : List (List Bool) :=
  [[true, false, true, false], [true, false, true, false], [false, true, true, false], [true, true, true, false]]

/-- **A client that knows only triples**: whatever four rows look the same are these rows, equal ones as often. -/
theorem constants {B : List (List Bool)} (h : ∀ S ∈ sets 3 [0, 1, 2, 3], Like bit bit S four B) :
    Like bit bit [0, 1, 2, 3] four B := like_of_triples (by decide) h

/-- The other row twice: the same rows as a set, and single features tell the lists apart. -/
theorem repeated : ¬ Like bit bit [0] four [[true, false, true, false], [false, true, true, false],
    [false, true, true, false], [true, true, true, false]] := by
  decide +kernel

/-! ## Two views on six fields -/

/-- The fields. -/
abbrev six : List Nat := [0, 1, 2, 3, 4, 5]

/-- What two lists of words show on some features. -/
abbrev Same (S : List (Nat × Nat)) (A B : List (List Nat)) : Prop :=
  Like (fun w q => says q w) (fun w q => says q w) S A B

/-- **A client.** It has four words on six fields, and another list agrees with them on all triples of features. Then
the other list has the same words. -/
theorem client {A B : List (List Nat)} (four : A.length = 4) (good : ∀ w ∈ A ++ B, w.Nodup ∧ ∀ x ∈ w, x ∈ six)
    (h : ∀ S ∈ sets 3 (features six), Same S A B) : A.Perm B := words_of_triples (by omega) good h

/-- Four words on seven fields. -/
def whole : List (List Nat) := [[0, 1, 2, 6, 3, 4, 5], [6, 5, 4], [], [6, 5, 4]]
/-- The words without the field 6, as somebody else has found them. -/
def found : List (List Nat) := [[5, 4], [], [0, 1, 2, 3, 4, 5], [5, 4]]

/-- The kernel compares the two views on the 1,562 choices of features. -/
theorem views : (whole.map (without 6)).Perm found :=
  client rfl (by decide +kernel) (by decide +kernel)

/-- Four words with all six fields. Each has the fields in pairs, and an even number of pairs is turned. -/
def even : List (List Nat) := [[0, 1, 2, 3, 4, 5], [1, 0, 3, 2, 4, 5], [1, 0, 2, 3, 5, 4], [0, 1, 3, 2, 5, 4]]
/-- An odd number is turned. -/
def odd : List (List Nat) := [[1, 0, 2, 3, 4, 5], [0, 1, 3, 2, 4, 5], [0, 1, 2, 3, 5, 4], [1, 0, 3, 2, 5, 4]]

/-- **Two features at a time aren't enough for words either.** One triple tells the lists apart. -/
theorem swapped : (∀ S ∈ sets 2 (features six), Same S even odd) ∧ ¬ Same [(0, 1), (2, 3), (4, 5)] even odd ∧
    ¬ even.Perm odd :=
  ⟨by decide +kernel, by decide +kernel, fun h => absurd (h.mem_iff.mp List.mem_cons_self) (by decide)⟩

/-! ## No existence -/

/-- Core's own instance uses choice. -/
local instance {α : Type} [DecidableEq α] (l m : List α) : Decidable (l.Perm m) :=
  decidable_of_iff _ Cleap.Bridge.Regions.isPerm_iff_nc

/-- **Views that fit together without rows.** Each three of four features show the four even rows. On any two features
such a view shows all four pairs of bits, so any two views agree on what they share. But no list of rows shows even
three of them. -/
theorem no_rows : (∀ S ∈ [[0, 1], [0, 2], [1, 2]],
      (view bit S (parity 3 false)).Perm [[true, true], [true, false], [false, true], [false, false]]) ∧
    ∀ (α : Type) (a : α → Nat → Bool) (A : List α),
      ¬ ∀ S ∈ [[0, 1, 2], [0, 1, 3], [0, 2, 3]], (view a S A).Perm (parity 3 false) := by
  refine ⟨by decide +kernel, fun α a A h => ?_⟩
  have h₁ := h [0, 1, 2] (by decide)
  have h₂ := h [0, 1, 3] (by decide)
  have h₃ := h [0, 2, 3] (by decide)
  -- some row has the feature 2 and not 3, by the third view
  obtain ⟨r, hr, e⟩ := List.mem_map.mp (h₃.mem_iff.mpr (show [true, true, false] ∈ parity 3 false by decide))
  have e₂ : a r 2 = true := (List.cons.inj (List.cons.inj e).2).1
  have e₃ : a r 3 = false := (List.cons.inj (List.cons.inj (List.cons.inj e).2).2).1
  -- the first two views say that these features are equal
  have p₁ := (parity_mem (h₁.mem_iff.mp (List.mem_map_of_mem hr))).2
  have p₂ := (parity_mem (h₂.mem_iff.mp (List.mem_map_of_mem hr))).2
  change xor (a r 0) (xor (a r 1) (xor (a r 2) false)) = false at p₁
  change xor (a r 0) (xor (a r 1) (xor (a r 3) false)) = false at p₂
  rw [e₂] at p₁
  rw [e₃] at p₂
  revert p₁ p₂
  cases a r 0 <;> cases a r 1 <;> decide

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Tests.REP170.pairs_fail' depends on axioms: [propext] -/
#guard_msgs in #print axioms pairs_fail
/-- info: 'Cleap.Tests.REP170.sharp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sharp
/-- info: 'Cleap.Tests.REP170.client' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms client
/-- info: 'Cleap.Tests.REP170.views' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms views
/-- info: 'Cleap.Tests.REP170.swapped' depends on axioms: [propext] -/
#guard_msgs in #print axioms swapped
/-- info: 'Cleap.Tests.REP170.no_rows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms no_rows

end Cleap.Tests.REP170
