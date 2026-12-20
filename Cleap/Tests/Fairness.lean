import Cleap.Tests.SumTo
import KicsLean.FairDiscovery
import KicsLean.DepthFirst
open Cleap.Std (N)

/-!
# Cleap.Tests.Fairness: resources, the growing competitor and the fair schedule (step F1)

doc/TASK-F1.md, T0–T7, T9; doc/DESIGN.md L19, D23, Q18.

* **T0** `searchFair` agrees with `search` on `positive`, `sumTo 3` and `q`; the old search is
  the constant-budget instance of `searchStages` (`KicsLean.searchRounds_eq_searchStages`).
* **T1** the 2×2 resource test on `sumTo 3`: each flag says which resource ran out.
* **T2** a single round is not monotone in fuel at fixed nodes (`lose`), while the accumulated
  result keeps the answer.
* **T3** the growing competitor `behind2 4`: the answer `1` is never covered by the search at
  the constant budget 16, for any `k`, although it is an answer and its own branch fits in 16
  nodes; the fair schedule covers it.
* **T4** the conjunction `conj`: `1` is found at every fair stage once it has 4 nodes, and no
  stage is exhaustive. Pull-tabbing with breadth-first search has no goal order, so this case is
  easy here; it is hard only for depth-first search (T9).
* **T5** `sumTo_covers_iff_fair`: R1's G2 over the fair search (`KicsLean.FairSound`).
* **T6** `behind2_discovered`: the discovery theorem (`KicsLean.FairDiscovery`) instantiated:
  every fair run from stage 3 on covers `1`.
* **T7** `wide_missed`: without a branching bound, the coupled schedule misses a depth-2 value.
* **T9** `dfs_contrast_bfs`, `dfs_contrast_misses`, `dfs_contrast_finds`: depth-first search under the same stages misses both answers.
-/

namespace Cleap.Tests.Fairness

open Cleap.Tests
open KicsLean (searchAt Stage searchStages fairStages)

/-! ## The programs -/

/-- Never true, and structural on its argument: on a free argument it narrows forever. -/
@[logic] def never : N → Bool
  | .zero => false
  | .succ m => never m

/-- A finite answer (`1`, needing fuel `d + 1`) behind a growing competing branch. -/
@[logic] def behind2 (d : N) : N :=
  (let x : N := free; never x &> N.zero) <|>
  (let y : N := free; (Constraints.add y N.zero =:= d) &> N.succ N.zero)

/-- The answer branch of `behind2` alone. -/
@[logic] def branch2 (d : N) : N :=
  let y : N := free
  (Constraints.add y N.zero =:= d) &> N.succ N.zero

/-- A conjunction: the left solution `0` has an unbounded right search, the right solution
`1` succeeds at once. -/
@[logic] def conj : N :=
  let x : N := N.zero <|> N.succ N.zero
  let y : N := free
  (match x with
    | .zero => never y
    | .succ _ => true) &> x

/-- A ground answer four choices deep, behind the competitor: it needs no fuel. -/
@[logic] def lose : N :=
  (let x : N := free; never x &> N.zero) <|>
    (failed <|> (failed <|> (failed <|> (failed <|> N.succ N.zero))))

/-- Ground values of the answers. -/
def values (as : List (KicsLean.Answer N.L)) : List (Option Nat) :=
  as.map fun a => Milestone.toNat? a.value

/-- The numeral `4`. -/
def four : N := .succ (.succ (.succ (.succ .zero)))

/-! ## T0: the fair search agrees with the old one where both finish -/

theorem t0 :
    values (OpenAnswer.positive.R.searchFair 4).answers =
        values (OpenAnswer.positive.R.search 4).answers ∧
      (OpenAnswer.positive.R.searchFair 4).flags.exhaustive = true ∧
    values ((SumTo.sumTo.R (n 3)).searchFair 4).answers =
        values ((SumTo.sumTo.R (n 3)).search 8).answers ∧
      ((SumTo.sumTo.R (n 3)).searchFair 4).flags.exhaustive = true ∧
    values (Constraints.q.R.searchFair 4).answers = values (Constraints.q.R.search 8).answers ∧
      (Constraints.q.R.searchFair 4).flags.exhaustive = true := by
  decide +kernel

/-! ## T1: which resource ran out -/

/-- **T1.** On `sumTo 3`: enough fuel and few nodes gives a budget cut only; little fuel and
enough nodes gives a narrowing cut only; both enough is exhaustive; neither sets both. -/
theorem t1 :
    let P := (SumTo.sumTo.R (n 3)).run
    (searchAt P 8 10).flags = ⟨false, true, false⟩ ∧
    (searchAt P 2 1000).flags = ⟨true, false, false⟩ ∧
    (searchAt P 4 1000).flags = ⟨false, false, false⟩ ∧
    (searchAt P 1 5).flags = ⟨true, true, false⟩ := by
  decide +kernel

/-! ## T2: a round is not monotone in fuel at fixed nodes -/

/-- **T2.** At 13 nodes, fuel 0 finds `1` (the competitor is cut at once) and fuel 1 doesn't
(the competitor's expansion uses the nodes first). The accumulated result keeps the answer. -/
theorem t2 :
    values (searchAt lose.R.run 0 13).answers = [some 1] ∧
    values (searchAt lose.R.run 1 13).answers = [] ∧
    values (searchStages true lose.R.run [⟨0, 13⟩, ⟨1, 13⟩] ⟨[], KicsLean.Flags.none, []⟩).answers =
      [some 1] := by
  decide +kernel

/-! ## T3: the growing competitor -/

/-- The rounds of `behind2 4` at 16 nodes: no answer up to fuel 4, and no narrowing cut at
fuel 4. -/
theorem behind2_rounds :
    (∀ f, f ≤ 4 → (searchAt (behind2.R four).run f 16).answers.length = 0) ∧
    (searchAt (behind2.R four).run 4 16).flags.narrowingCut = false := by
  refine ⟨fun f hf => ?_, by decide +kernel⟩
  match f, hf with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => decide +kernel

/-- No round of `behind2 4` at 16 nodes has an answer, at any fuel: up to fuel 4 by
evaluation, from 4 on because the round at fuel 4 is repeated exactly
(`Refining.searchAt_stable`). -/
theorem behind2_round_empty (f : Nat) : (searchAt (behind2.R four).run f 16).answers = [] := by
  rcases Nat.le_total f 4 with h | h
  · exact List.eq_nil_of_length_eq_zero (behind2_rounds.1 f h)
  · rw [KicsLean.Refining.searchAt_stable (behind2.R four) 16 h behind2_rounds.2]
    exact List.eq_nil_of_length_eq_zero (behind2_rounds.1 4 (Nat.le_refl _))

/-- **T3, never at the constant budget.** For every `k`, `search k 16` reports nothing, so it
covers no value: growing the fuel alone never reaches the answer (D23). -/
theorem behind2_never (k : Nat) (v : N) : ¬ KicsLean.Covers ((behind2.R four).search k 16) v := by
  rintro ⟨a, ha, _⟩
  obtain ⟨f, hf⟩ := KicsLean.Refining.search_mem (behind2.R four) k 16 a ha
  rw [behind2_round_empty f] at hf
  cases hf

/-- **T3, the answer exists:** `1` is an answer of `behind2 4`, from a round at fuel 5 with
enough nodes and the generated goodness (S3, `searchAt_has_instance`). -/
theorem behind2_answers : KicsLean.answersRaw (behind2.R four).run (N.L.ofVal 1) := by
  have h : ∃ a ∈ (searchAt (behind2.R four).run 5 1000).answers, Milestone.toNat? a.value = some 1 := by
    decide +kernel
  obtain ⟨a, ha, hv⟩ := h
  obtain ⟨σ, v, _, _, hi, hans⟩ :=
    KicsLean.searchAt_has_instance (behind2.R four).run 5 1000 (behind2.R.good four 5) a ha
  rw [Milestone.eq_of_ground hv hi] at hans
  exact hans

/-- **T3, the answer's branch fits the budget:** alone, it is exhaustive at fuel 5 in 11 of
the 16 nodes. The competitor, not the answer, outgrows the budget. -/
theorem branch2_fits :
    (searchAt (branch2.R four).run 5 16).flags.exhaustive = true ∧
    (searchAt (branch2.R four).run 5 16).nodes = 11 ∧
    values (searchAt (branch2.R four).run 5 16).answers = [some 1] := by
  decide +kernel

/-- **T3, the fair schedule covers it:** with fuel and nodes both doubling (`base = 16`), `1`
is reported at stage 3 (fuel 8, 128 nodes) and the run goes on, never exhaustive. -/
theorem behind2_fair :
    values ((behind2.R four).searchFair 5).answers = [some 1] ∧
    ((behind2.R four).searchFair 5).perRound =
      [(1, 11, 0), (2, 15, 0), (4, 23, 0), (8, 31, 1), (16, 47, 0), (32, 79, 0)] := by
  decide +kernel

/-! ## T4: the conjunction -/

/-- **T4.** With the smallest coupled budgets (`base = 1`: stage `j` has fuel and nodes `2 ^ j`),
`1` is found at every stage from 2 on (4 nodes are enough for it at any fuel), and no stage up
to 6 is exhaustive: the left solution's right search never ends. -/
theorem conj_fair :
    ∀ j, j ≤ 6 → values (searchAt conj.R.run (2 ^ j) (2 ^ j)).answers =
        (if j < 2 then [] else [some 1]) ∧
      (searchAt conj.R.run (2 ^ j) (2 ^ j)).flags.exhaustive = false := by
  intro j hj
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => decide +kernel

/-! ## T5: exactness over stages -/

/-- **T5.** `SumTo.covers_iff` over the fair search: for every target `k` and every fair run of
`sumTo k` that reports exhaustive, the covered values are exactly the `x` of the solutions of
`add x y = k`. -/
theorem sumTo_covers_iff_fair (k : N) (j base : Nat)
    (hex : ((SumTo.sumTo.R k).searchFair j base).flags.exhaustive = true) (v : N) :
    KicsLean.Covers ((SumTo.sumTo.R k).searchFair j base) v ↔
      ∃ w, Correspondence.addS v w = k :=
  KicsLean.Refining.searchOver_covers_iff (SumTo.sumTo.R k) (SumTo.sumTo.R.good k) _
    (KicsLean.fairStages_ne_nil base j) (KicsLean.fairStages_sorted base j) hex _
    (fun _ h => SumTo.answers_sound h)
    (fun v ⟨w, hw⟩ => ⟨SumTo.σS v w, SumTo.m₀ v, SumTo.σS_coherent v w,
      fun _ hm => SumTo.sem_sumTo hw hm⟩) v

/-- An exhaustive fair run of `sumTo 3` exists (stage 2, fuel 4), so T5 is not vacuous. -/
theorem sumTo3_fair_exhaustive : ((SumTo.sumTo.R (n 3)).searchFair 4).flags.exhaustive = true := by
  decide +kernel

/-! ## T6: fair discovery, instantiated -/

/-- The value of a probe, if it is one. -/
def valueOf? : KicsLean.Probe N.L → Option N.L
  | .value v => some v
  | _ => none

/-- The tree of `behind2 4` at fuel 8 branches at most twice above depth 6, and its answer
`1` is a derivation of depth 6 at fuel 5. -/
theorem behind2_shape :
    KicsLean.BranchingUpTo 2 ((behind2.R four).run 8 KicsLean.Supply.root) 6 ∧
    ∃ D ∈ KicsLean.levels ((behind2.R four).run 5 KicsLean.Supply.root) 6,
      ((valueOf? (KicsLean.Normalize.probe D ((behind2.R four).run 5 KicsLean.Supply.root))).bind
        Milestone.toNat?) = some 1 := by
  refine ⟨fun j hj D hD => ?_, by decide +kernel⟩
  have : ∀ j, j < 6 → ∀ D ∈ KicsLean.levels ((behind2.R four).run 8 KicsLean.Supply.root) j,
      (KicsLean.kids ((behind2.R four).run 8 KicsLean.Supply.root) D).length ≤ 2 := by
    decide +kernel
  exact this j hj D hD

/-- **T6 on `behind2 4`.** By `Refining.searchOver_discovers`, with `A = 2` and depth 6:
`width 2 6 = 127` nodes are enough, and stage 3 of the fair schedule (fuel 8, 128 nodes) has
them. So **every** fair run from stage 3 on covers `1`, which matches the observed stage 3
(`behind2_fair`), whereas the constant budget 16 never does (`behind2_never`). -/
theorem behind2_discovered (k : Nat) (hk : 3 ≤ k) :
    KicsLean.Covers ((behind2.R four).searchFair k) (N.L.ofVal 1) := by
  obtain ⟨hA, D, hD, hv⟩ := behind2_shape
  let t := (behind2.R four).run 5 KicsLean.Supply.root
  cases hp : valueOf? (KicsLean.Normalize.probe D t) with
  | none => simp [t, hp] at hv
  | some x =>
    have hx : KicsLean.Normalize.probe D t = .value x := by
      revert hp; cases KicsLean.Normalize.probe D t <;> simp [valueOf?]
    simp only [t, hp, Option.bind_some] at hv
    have hd : KicsLean.Derivation t 6 D x := ⟨hD, hx⟩
    -- A coherent valuation that satisfies the derivation's map (S3 on a round that has it).
    have ha : (⟨x, D⟩ : KicsLean.Answer N.L) ∈ (searchAt (behind2.R four).run 8 128).answers :=
      KicsLean.searchAt_levels _ 8 hA (by decide) (Nat.le_refl _)
        (KicsLean.Derivation.mono (behind2.R four) (by decide) hd)
    obtain ⟨σ, v, hc, hs, hi, _⟩ :=
      KicsLean.searchAt_has_instance (behind2.R four).run 8 128 (behind2.R.good four 8) _ ha
    have hv1 := Milestone.eq_of_ground hv hi
    subst hv1
    exact KicsLean.Refining.searchOver_discovers (behind2.R four) (behind2.R.good four)
      (fairStages 16 k) (KicsLean.fairStages_sorted 16 k) hd (KicsLean.fairStage_mem 16 hk)
      (by decide) hA (by decide) hc hs hi

/-! ## T7: without bounded branching, no budget suffices -/

/-- A hand-built program whose choices have arity `16 (n + 1)` at fuel `n`: the only value is
the last node of depth 2, behind `(16 (n + 1)) ^ 2` others. (It does not refine with fuel, so
it is searched as a plain program.) -/
def wide : KicsLean.Program KicsLean.N.L := fun n _ =>
  .choice (.prog [0]) (List.replicate (16 * (n + 1)) 0) fun k =>
    .choice (.prog [1]) (List.replicate (16 * (n + 1)) 0) fun k' =>
      if k + 1 = 16 * (n + 1) ∧ k' + 1 = 16 * (n + 1) then .zero else .fail

/-- **T7.** `wide` has its value at fuel 0 (a derivation of depth 2), but the coupled schedule
with `base = 16` reports nothing in its first six stages (fuel up to 32, nodes up to 512):
each stage's budget is linear in the fuel, the nodes before the value quadratic. Bounded
branching (K5) is what makes `width A d` a fixed budget. Observed for the stages tested; the
statement for every stage is not proved. -/
theorem wide_missed :
    (searchAt wide 0 1000).answers.length = 1 ∧
    (searchStages true wide (fairStages 16 5) ⟨[], KicsLean.Flags.none, []⟩).answers.length = 0 := by
  decide +kernel

/-! ## T9: depth-first search is not fair under the coupled schedule -/

/-! **T9.** Under the coupled schedule with `base = 2` (stage `j`: fuel `2 ^ j`, nodes
`2 ^ (j + 1)`), breadth-first search reports `behind2`'s and `conj`'s answer, while the
test-only depth-first search (`KicsLean.searchStagesDfs`) reports nothing through stage 5:
the left branch at fuel `f` has about `2 f + 7` nodes, more than the stage's `2 f`. With
`base = 3` the budget outgrows the left branch and depth-first search finds both. Observed for
the stages tested (K10); not proved for every stage. -/

theorem dfs_contrast_bfs :
    values ((behind2.R four).searchFair 5 2).answers = [some 1] ∧
    values (conj.R.searchFair 5 2).answers = [some 1] := by
  decide +kernel

theorem dfs_contrast_misses :
    values (KicsLean.searchStagesDfs (behind2.R four).run (fairStages 2 5)
      ⟨[], KicsLean.Flags.none, []⟩).answers = [] ∧
    values (KicsLean.searchStagesDfs conj.R.run (fairStages 2 5)
      ⟨[], KicsLean.Flags.none, []⟩).answers = [] := by
  decide +kernel

theorem dfs_contrast_finds :
    values (KicsLean.searchStagesDfs (behind2.R four).run (fairStages 3 5)
      ⟨[], KicsLean.Flags.none, []⟩).answers = [some 1] ∧
    values (KicsLean.searchStagesDfs conj.R.run (fairStages 3 5)
      ⟨[], KicsLean.Flags.none, []⟩).answers = [some 1] := by
  decide +kernel

/-! ## TASK-C1b T10: a run of no stages -/

/-- **T10 (W10).** A run over no stages reports a budget cut, not exhaustive; the public search,
which always runs a stage, is unchanged. -/
theorem t10_no_stages :
    (lose.R.searchOver []).flags.exhaustive = false ∧ (lose.R.searchOver []).flags.budgetCut = true :=
  ⟨KicsLean.Refining.searchOver_nil _, rfl⟩

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Tests.Fairness.behind2_discovered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms behind2_discovered


/-- info: 'Cleap.Tests.Fairness.sumTo_covers_iff_fair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sumTo_covers_iff_fair


/-- info: 'Cleap.Tests.Fairness.behind2_never' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms behind2_never

/-- info: 'Cleap.Tests.Fairness.behind2_answers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms behind2_answers

/-- info: 'Cleap.Tests.Fairness.behind2_fair' does not depend on any axioms -/
#guard_msgs in #print axioms behind2_fair

/-- info: 'KicsLean.searchRounds_eq_searchStages' does not depend on any axioms -/
#guard_msgs in #print axioms KicsLean.searchRounds_eq_searchStages

end Cleap.Tests.Fairness
