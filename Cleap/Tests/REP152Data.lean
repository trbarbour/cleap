import Cleap.Bridge.REP121Order
import Cleap.Bridge.REP152Alone
import Cleap.Tests.REP150Data

/-!
# Cleap.Tests.REP152Data: the start of the search for all tables that lack one list (step REP152)

doc/TASK-LEAN-AFTER-1314.md; results in doc/reports/REPORT-REP152.md. The table has the six fields `0` to `5`, named along its pairs,
and lacks one list `q` of four fields or more (`Ranked`, step REP121). The search is that of step REP150. Its first lessons are
premises: "it isn't this table", for each table that is known.

* `course`: a course that starts with these premises. **`among`**: if its other parts are right, and its last lesson only has words
  that each table has, the table is one of these. The courses are in `REP152One` to `REP152Four`.
-/

namespace Cleap.Tests.REP152

open Cleap.Trace.Obs.FieldsEnv Reuse Open.Learn
open Absent (Word)
open REP150 (S₆ good₆ right)

/-- The words of some tables, with `0` after each. -/
def base (ns : List Nat) : List Nat := ns.flatMap fun n => listOf S₆ n ++ [0]

/-- The course for `q` that starts with these tables. -/
def course (q : Word) (ns : List Nat) (parts steps : List (List Nat)) : Course := ⟨[q], [[]], base ns :: parts, [] :: steps⟩

/-- What is asked of it, but for the certificates. -/
def sound (q : Word) (ns : List Nat) (parts : List (List Nat)) : Bool :=
  apart S₆.xs [q] && fair S₆.xs [q] [] && decide (cut (base ns) [] = ns.map (listOf S₆)) &&
    (told parts).any fun l => l.all fun n => match S₆.words[n]? with
      | some v => Single.sure.any (Absent.same v)
      | none => false

/-- **There are no other tables**: a table that lacks `q` has all words of one of these. -/
def Only (q : Word) (ns : List Nat) : Prop :=
  ∀ ws, Single.Ranked ws q → ∃ n ∈ ns, ∀ v ∈ S₆.words, n.testBit (S₆.code v) = true → v ∈ ws

/-- **The checks are enough.** -/
theorem among {q : Word} {ns : List Nat} {parts steps : List (List Nat)} (h : sound q ns parts = true)
    (hp : ∀ i, 1 ≤ i → i < parts.length + 1 → right (course q ns parts steps) i = true) : Only q ns := by
  intro ws R
  obtain ⟨h, h₃⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, h₂⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h₁, h₀⟩ := Bool.and_eq_true_iff.mp h
  have h₂ := of_decide_eq_true h₂
  refine Decidable.byContradiction fun no => ?_
  obtain ⟨l, hl, a⟩ := List.any_eq_true.mp h₃
  refine Course.sound (C := course q ns parts steps) good₆ (by decide) h₁ (List.all_eq_true.mpr fun t ht => List.mem_singleton.mp ht ▸ h₀)
    (P := fun ws => ¬ ∃ n ∈ ns, ∀ v ∈ S₆.words, n.testBit (S₆.code v) = true → v ∈ ws) (fun t ht ws => ?_) (b := 1) (fun l hl => ?_)
    hp _ (Nat.succ_le_succ (Nat.zero_le _)) (Nat.le_refl _) l ?_ ws no R.table fun v hv hc => ?_
  · obtain rfl := List.mem_singleton.mp ht
    rw [show (ws.map (List.map (turn ([] : List (Nat × Nat)).reverse))) = ws from
      (List.map_congr_left fun v _ => List.map_id' v).trans (List.map_id' ws)]
    exact id
  · replace hl : l ∈ cut (base ns) [] ++ [] := hl
    rw [List.append_nil, h₂] at hl
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hl
    intro ws no S hs
    refine no ⟨n, hn, fun v hv hb => ?_⟩
    by_cases c : S₆.code v = 0
    · have e : S₆.code [] = 0 := by decide
      exact code_inj good₆ hv (Pairs.in_words good₆ S (by decide) S.empty) (c.trans e.symm) ▸ S.empty
    · refine hs v hv (List.mem_filter.mpr ⟨List.mem_range.mpr (code_lt good₆ hv), Bool.and_eq_true_iff.mpr ⟨?_, hb⟩⟩)
      cases d : Nat.beq (S₆.code v) 0 with
      | false => rfl
      | true => exact (c (Nat.eq_of_beq_eq_true d)).elim
  · show l ∈ told (List.take (course q ns parts steps).parts.length (course q ns parts steps).parts)
    rw [List.take_length]
    exact List.mem_append_right _ hl
  · have t := List.all_eq_true.mp a _ hc
    have e : S₆.words[S₆.code v]? = some v := by
      obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hv
      have := code_at good₆ (List.getElem?_eq_some_iff.mpr ⟨hi, e⟩)
      rw [this]; exact List.getElem?_eq_some_iff.mpr ⟨hi, e⟩
    rw [e] at t
    obtain ⟨x, hx, e⟩ := List.any_eq_true.mp t
    exact R.words v (Absent.same_iff.mp e ▸ hx)

end Cleap.Tests.REP152
