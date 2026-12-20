import Cleap.Tests.Fairness
import Cleap.Tests.Solver
open Cleap.Std (N)

/-!
# Cleap.Tests.Exhibits: what the search does not promise (step C1, C1.5)

doc/TASK-C1.md, T13; doc/DESIGN.md D33 and K15 of the brief. The preserved observation is
coverage. Answer counts, answer order and value-level merging are present behaviour only: these
exhibits pin it so that a change is noticed, not because it is promised. They are the evidence for
`doc/REVIEW-D23-25.md`, questions 2 and 3.
-/

namespace Cleap.Tests.Exhibits

open Cleap.Tests
open Cleap.Tests.Fairness (values)

/-- `0` by binding a free variable. (A bare constructor body gets no generated bundle.) -/
@[logic] def zero1 : N := let x : N := free; (x =:= N.zero) &> x
@[logic] def zero2 : N := N.zero <|> N.zero
@[logic] def zeroOne : N := N.zero <|> N.succ N.zero
@[logic] def oneZero : N := N.succ N.zero <|> N.zero

/-- Same coverage, one answer against two. -/
theorem multiplicity :
    values (zero1.R.search 4).answers = [some 0] ∧
    values (zero2.R.search 4).answers = [some 0, some 0] ∧
    (zero1.R.search 4).flags.exhaustive = true ∧ (zero2.R.search 4).flags.exhaustive = true := by
  decide +kernel

/-- Same coverage, reversed order. -/
theorem order :
    values (zeroOne.R.search 4).answers = [some 0, some 1] ∧
    values (oneZero.R.search 4).answers = [some 1, some 0] := by
  decide +kernel

/-- More fuel rounds add no answer once a run is exhaustive. -/
theorem rounds :
    values (zero2.R.search 1).answers = values (zero2.R.search 8).answers := by
  decide +kernel

/-! ## Value-level merging loses coverage

Two residual answers with the same value (the free `x`) and stores `{x ≥ 1}` and `{x ≤ 0}`.
Merging answers by value keeps one store; the environment `x = 0` is covered before the merge and
not after it. -/

open KicsLean.Linear Cleap.Tests.Solver

/-- Answers as (value, store); keep the first answer for each value. -/
def mergeByValue : List (Nat × List Atom) → List (Nat × List Atom)
  | [] => []
  | (v, Γ) :: rest => (v, Γ) :: (mergeByValue rest).filter fun p => p.1 != v

/-- An environment is covered when some answer's store holds in it. -/
def CoveredBy (as : List (Nat × List Atom)) (ρ : Nat → Int) : Prop := ∃ p ∈ as, Models ρ p.2

def twoResiduals : List (Nat × List Atom) := [(0, [xGe1]), (0, [xLe0])]

theorem merge_shape : mergeByValue twoResiduals = [(0, [xGe1])] := by decide

theorem merge_loses :
    CoveredBy twoResiduals (fun _ => 0) ∧ ¬ CoveredBy (mergeByValue twoResiduals) (fun _ => 0) := by
  constructor
  · refine ⟨(0, [xLe0]), List.mem_cons_of_mem _ List.mem_cons_self, Models.singleton.mpr ?_⟩
    decide
  · rw [merge_shape]
    rintro ⟨p, hp, hm⟩
    rw [List.mem_singleton] at hp
    subst hp
    exact absurd (Models.singleton.mp hm) (by decide)

/-- info: 'Cleap.Tests.Exhibits.merge_loses' depends on axioms: [propext] -/
#guard_msgs in #print axioms merge_loses

end Cleap.Tests.Exhibits
