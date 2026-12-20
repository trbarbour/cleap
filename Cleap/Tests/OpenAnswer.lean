import Cleap.Tests.Milestone
import Cleap.Tests.Rigid
import KicsLean.OpenAnswer
import KicsLean.SortedAnswers
open Cleap.Std (N)

/-!
# Cleap.Tests.OpenAnswer: one answer for infinitely many solutions, and absence (step R1)

doc/TASK-R1.md, R1.1 and R1.2; doc/DESIGN.md L17 (answers denote relations), L19 (fair
convergence: exhaustive means complete, starved means nothing), D12, D23.

**R1.1 `positive`** (`(x =:= succ y) &> x`): the search reports *one* answer, `succ _1` with `_1`
undecided (residual, K2), and that answer stands for every positive number.

* **P1** `search1_result`: exhaustive at 1 round, counts pinned, one residual answer.
* **P2** `sem_positive`: search-free, at **every** fuel `m` (no fuel is needed: `=:=` binds and
  never narrows, `KicsLean.N.L.need_unify`), with an explicit coherent valuation (K5).
* **P3** `search_sound`, **P4** `covers_iff` (every exhaustive run), **P5** `answer_instances`
  (the one reported answer has an instance for every positive number), **P6** `answers_iff`.

**R1.2 the negative control `cyclic`** (`(x =:= succ x) &> x`):

* **C1** `cyclic_search`: exhaustive, no answers; the occurs check rejects the alias.
* **C2** `cyclic_no_answer`: no value under any coherent valuation, without search.
* **C3** `cyclic_absent`: absence from C1 and E2 alone, at every fuel.
* **C4** `starved`: runs whose node budget is too small say `budgetCut`, not exhaustive, and
  `Refining.search` runs every round (no early stop).
* **C5** `c5b_exhausts`: a tier 2 identity on a free `Bool` exhausts, unlike `c5f`.

Tests **O1**–**O3** are `#guard`s and pinned theorems below.
-/

namespace Cleap.Tests.OpenAnswer

open Cleap.Tests
open KicsLean (Covers Valuation Coherent Instance)
open KicsLean.Tests.Milestone (num)

/-! ## The queries -/

@[logic] def positive : N :=
  let x : N := free
  let y : N := free
  (x =:= N.succ y) &> x

@[logic] def cyclic : N :=
  let x : N := free
  (x =:= N.succ x) &> x

/-- The two root variables of a query at the root supply. -/
abbrev xId : KicsLean.ID := Cleap.Supply.idAt 0 KicsLean.Supply.root
abbrev yId : KicsLean.ID := Cleap.Supply.idAt 1 KicsLean.Supply.root

theorem xId_eq : xId = .prog [0] := rfl
theorem yId_eq : yId = .prog [1] := rfl

/-! ## Reference readings and goodness -/

theorem toRef_positive (n : Nat) (s : KicsLean.Supply) :
    (positive.L n s).toRef = KicsLean.ensure.L n
      (KicsLean.unify (Cleap.Supply.site 2 s) (KicsLean.N.L.hole (Cleap.Supply.idAt 0 s))
        (KicsLean.N.L.succ (.hole (Cleap.Supply.idAt 1 s))))
      (.hole (Cleap.Supply.idAt 0 s)) := by
  simp only [positive.L, _root_.Bool.L.toRef_ofRef]
  rw [Milestone.toRef_hom.ensure_L, Milestone.unify_eq]
  rfl

theorem toRef_cyclic (n : Nat) (s : KicsLean.Supply) :
    (cyclic.L n s).toRef = KicsLean.ensure.L n
      (KicsLean.unify (Cleap.Supply.site 1 s) (KicsLean.N.L.hole (Cleap.Supply.idAt 0 s))
        (KicsLean.N.L.succ (.hole (Cleap.Supply.idAt 0 s))))
      (.hole (Cleap.Supply.idAt 0 s)) := by
  simp only [cyclic.L, _root_.Bool.L.toRef_ofRef]
  rw [Milestone.toRef_hom.ensure_L, Milestone.unify_eq]
  rfl

theorem positive_good (n : Nat) :
    KicsLean.Completes.Good (positive.R.run n KicsLean.Supply.root) := by
  show KicsLean.Completes.Good (positive.L n _).toRef
  rw [toRef_positive]
  exact KicsLean.ensure.L_goodN n (KicsLean.N.L.unify_good _ (KicsLean.free_goodN _ _)
    (.succ (KicsLean.free_goodN _ _))) (KicsLean.free_goodN _ _)

theorem cyclic_good (n : Nat) :
    KicsLean.Completes.Good (cyclic.R.run n KicsLean.Supply.root) := by
  show KicsLean.Completes.Good (cyclic.L n _).toRef
  rw [toRef_cyclic]
  exact KicsLean.ensure.L_goodN n (KicsLean.N.L.unify_good _ (KicsLean.free_goodN _ _)
    (.succ (KicsLean.free_goodN _ _))) (KicsLean.free_goodN _ _)

/-! ## Values of the generated type, through the reference -/

/-- The generated `sem` is the reference's, through `toRef` and `ofVal`. -/
theorem sem_eq (σ : Valuation) (t : N.L) :
    KicsLean.Semantics.sem σ t = (KicsLean.N.L.sem σ t.toRef).map N.L.ofVal := rfl

/-- A generated value of a term is the `ofVal` of a reference value. -/
theorem sem_value {σ : Valuation} {t : N.L} {v : N}
    (h : KicsLean.Semantics.sem σ t = .value v) :
    KicsLean.N.L.sem σ t.toRef = .value (N.L.toVal v) := by
  rw [sem_eq] at h
  cases hs : KicsLean.N.L.sem σ t.toRef with
  | value w =>
    rw [hs] at h
    cases h
    rw [N.L.toVal_ofVal]
  | fail => rw [hs] at h; cases h
  | cut => rw [hs] at h; cases h

/-- The native approximation order is reflexive. -/
theorem approx_refl : ∀ t : N.L, N.L.Approx t t
  | .zero => .zero
  | .succ t => .succ (approx_refl t)
  | .choice _ _ alts => .choice fun k => approx_refl (alts k)
  | .fail => .fail
  | .hole i => .hole i
  | .guard _ _ x => .guard (approx_refl x)
  | .cut => .cut _

/-- A value survives refinement in the generated type: through `toRef_mono` and the reference
lemma `KicsLean.N.L.sem_approx`. -/
theorem sem_mono (σ : Valuation) {t t' : N.L} {v : N} (h : KicsLean.ApproxOrder.le t t')
    (hv : KicsLean.Semantics.sem σ t = .value v) : KicsLean.Semantics.sem σ t' = .value v := by
  have h' := KicsLean.N.L.sem_approx σ (N.L.toRef_mono h) (sem_value hv)
  rw [sem_eq, h']
  show KicsLean.Sem.value (N.L.ofVal (N.L.toVal v)) = _
  rw [N.L.ofVal_toVal]

/-! ## R1.1 `positive` -/

/-- The witness valuation for `succ n`: `y := n`, `x := succ n`. Coherent by construction, so
`x`'s argument hole means `n` too (K5). -/
def σP (n : N) : Valuation :=
  Valuation.ofRoots fun p =>
    if p = [0] then num (N.L.toVal n + 1)
    else if p = [1] then num (N.L.toVal n) else .app 0 []

theorem σP_coherent (n : N) : Coherent (σP n) := Valuation.ofRoots_coherent _

/-- **P2.** Search-free success at every fuel `m`: `positive` needs no fuel at all. -/
theorem sem_positive (n : N) (m : Nat) :
    KicsLean.Semantics.sem (σP n) (positive.L m KicsLean.Supply.root) = .value (N.succ n) := by
  have hx : KicsLean.N.L.sem (σP n) (.hole xId) = .value (N.L.toVal n + 1) := by
    show KicsLean.Sem.ofOption (KicsLean.N.L.decode (num (N.L.toVal n + 1))) = _
    rw [KicsLean.N.L.decode_num]; rfl
  have hy : KicsLean.N.L.sem (σP n) (.succ (.hole yId)) = .value (N.L.toVal n + 1) := by
    show KicsLean.Sem.map (· + 1) (KicsLean.Sem.ofOption (KicsLean.N.L.decode (num (N.L.toVal n)))) = _
    rw [KicsLean.N.L.decode_num]; rfl
  have hu := KicsLean.N.L.unify_complete (σP_coherent n) (Cleap.Supply.site 2 KicsLean.Supply.root)
    hx hy
  rw [if_pos rfl] at hu
  have he : KicsLean.N.L.sem (σP n) (KicsLean.ensure.L m
      (KicsLean.unify (Cleap.Supply.site 2 KicsLean.Supply.root) (KicsLean.N.L.hole xId)
        (KicsLean.N.L.succ (.hole yId))) (KicsLean.N.L.hole xId)) =
      KicsLean.N.L.sem (σP n) (.hole xId) :=
    KicsLean.Bool.L.ensure.L_complete (R := KicsLean.N.L) (β := Nat) hu
      (by rw [KicsLean.N.L.need_unify]; exact Nat.zero_le _)
  rw [sem_eq, toRef_positive]
  change KicsLean.Sem.map N.L.ofVal (KicsLean.N.L.sem (σP n) (KicsLean.ensure.L m
      (KicsLean.unify (Cleap.Supply.site 2 KicsLean.Supply.root) (KicsLean.N.L.hole xId)
        (KicsLean.N.L.succ (.hole yId))) (KicsLean.N.L.hole xId))) = _
  rw [he, hx]
  show KicsLean.Sem.value (N.succ (N.L.ofVal (N.L.toVal n))) = _
  rw [N.L.ofVal_toVal]

/-- Sound half of P6, against the reference: the value of `x` is a successor. -/
theorem answers_sound {v : N} (h : KicsLean.answersRaw positive.R.run v) : ∃ n, v = N.succ n := by
  obtain ⟨m, σ, hσ, hv⟩ := h
  have hv' := sem_value hv
  change KicsLean.N.L.sem σ (positive.L m KicsLean.Supply.root).toRef = _ at hv'
  rw [toRef_positive] at hv'
  obtain ⟨hb, hx⟩ := KicsLean.Bool.L.ensure.L_sound (R := KicsLean.N.L) (β := Nat) hv'
  obtain ⟨g, hg₁, hg₂⟩ := KicsLean.N.L.unify_sound hσ _ hb
  -- `σ x = g` and `g = succ (σ y)`.
  have h1 : σ xId = g := by injection hg₁
  have h2 : KicsLean.GTerm.app 1 [σ yId] = g := by injection hg₂
  have hx' : KicsLean.Sem.ofOption (KicsLean.N.L.decode (σ xId)) =
      KicsLean.Sem.value (N.L.toVal v) := hx
  rw [h1, ← h2] at hx'
  simp only [KicsLean.N.L.decode] at hx'
  cases hd : KicsLean.N.L.decode (σ yId) with
  | none => rw [hd] at hx'; cases hx'
  | some w =>
    rw [hd] at hx'
    have hw : w + 1 = N.L.toVal v := by injection hx'
    refine ⟨N.L.ofVal w, ?_⟩
    rw [← N.L.ofVal_toVal v, ← hw]
    rfl

/-- **P6.** The denotation of `positive` is the positive numbers, without search. -/
theorem answers_iff (v : N) : KicsLean.answersRaw positive.R.run v ↔ ∃ n, v = N.succ n := by
  constructor
  · exact answers_sound
  · rintro ⟨n, rfl⟩
    exact ⟨0, σP n, σP_coherent n, sem_positive n 0⟩

/-! ## Well-typed answers (step N2) -/

theorem num_matchesTypeCode : ∀ k, KicsLean.matchesTypeCode .nat (num k) = true
  | 0 => rfl
  | k + 1 => num_matchesTypeCode k

theorem σP_wellTyped (n : N) : KicsLean.WellTypedValuation positive.ctx (σP n) := by
  have hF : KicsLean.FlatCtx positive.ctx := by
    intro p a b h
    simp only [positive.ctx, positive.ctxR] at h
    split at h
    · cases h
    · split at h <;> cases h
  refine KicsLean.wellTyped_ofRoots hF fun p s h => ?_
  simp only [positive.ctx, positive.ctxR] at h
  split at h
  · cases h
  · rename_i m rest hp
    split at h
    · cases h
      have : p = [0] := by
        have := congrArg List.reverse hp
        simpa using this
      subst this
      exact num_matchesTypeCode _
    · cases h
      have : p = [1] := by
        have := congrArg List.reverse hp
        simpa using this
      subst this
      exact num_matchesTypeCode _
    · cases h

/-- **P7, well-typed.** Every positive number is a well-typed answer of `positive`, and nothing else is. -/
theorem wellTyped_answers_iff (v : N) :
    KicsLean.answers positive.ctx positive.R.run v ↔ ∃ n, v = N.succ n := by
  constructor
  · exact fun h => answers_sound h.raw
  · rintro ⟨n, rfl⟩
    exact ⟨0, σP n, σP_coherent n, σP_wellTyped n, sem_positive n 0⟩

/-- **P3.** Every instance of every reported answer of every run is a positive number. -/
theorem search_sound (k budget : Nat) :
    ∀ a ∈ (positive.R.search k budget).answers, ∀ (σ : Valuation) (v : N), Coherent σ →
      (σ ⊨ a.map) → Instance σ a.value v → ∃ n, v = N.succ n :=
  fun a ha σ v hσ hs hi =>
    answers_sound (KicsLean.Refining.search_answers positive.R positive_good k budget a ha σ v
      hσ hs hi)

/-- **P4.** For every run that reports exhaustive, the covered values are exactly the positive
numbers: K4 from P2 (threshold `0`) and P6. -/
theorem covers_iff (k budget : Nat) (hex : (positive.R.search k budget).flags.exhaustive = true)
    (v : N) : Covers (positive.R.search k budget) v ↔ ∃ n, v = N.succ n :=
  KicsLean.Refining.covers_iff positive.R positive_good k budget hex _
    (fun _ h => answers_sound h)
    (fun _ ⟨n, hn⟩ => ⟨σP n, 0, σP_coherent n, fun m _ => hn ▸ sem_positive n m⟩) v

/-- Whether an answer is residual (K2), read through the reference. -/
def residual (a : KicsLean.Answer N.L) : Bool := KicsLean.N.L.residual a.map a.value.toRef

/-- The rendered value of an answer. -/
def render (a : KicsLean.Answer N.L) : String := KicsLean.N.L.render a.value.toRef

/-- The 1-round search. -/
abbrev r1 := positive.R.search 1

/-- **P1.** One round, 2 nodes, exhaustive, exactly one answer, and it is residual. -/
theorem search1_result :
    r1.flags.exhaustive = true ∧ r1.perRound = [(1, 2, 1)] ∧
    r1.answers.length = 1 ∧ r1.answers.all residual = true := by
  decide +kernel

-- **O1.** The answer is `succ _1`: `x` resolved through its map, with `y`'s hole open.
#guard r1.answers.map render = ["S(_1)"]

/-- **O2.** One round at fuel 0, 1 and 2: exhaustive, one residual answer, 2 nodes, every time
(`=:=` takes no fuel and `x` is never narrowed). -/
theorem searchAt_result :
    [0, 1, 2].map (fun n =>
        let r := KicsLean.searchAt positive.L n
        (r.flags.exhaustive, r.nodes, r.answers.length, r.answers.all residual)) =
      [(true, 2, 1, true), (true, 2, 1, true), (true, 2, 1, true)] := by
  decide +kernel

/-- **P5.** The one reported answer has an instance for every positive number: one finite
answer stands for infinitely many solutions (L17). -/
theorem answer_instances :
    ∃ a, r1.answers = [a] ∧ ∀ n : N, ∃ σ, Coherent σ ∧ (σ ⊨ a.map) ∧
      Instance σ a.value (N.succ n) := by
  obtain ⟨hex, -, hlen, -⟩ := search1_result
  match h : r1.answers, hlen with
  | [a], _ =>
    refine ⟨a, rfl, fun n => ?_⟩
    obtain ⟨a', ha', σ, hσ, hs, hi⟩ := (covers_iff 1 _ hex (N.succ n)).mpr ⟨n, rfl⟩
    have : a' = a := by
      change a' ∈ r1.answers at ha'
      rw [h] at ha'
      exact List.mem_singleton.mp ha'
    subst this
    exact ⟨σ, hσ, hs, hi⟩

/-- **P5**, as S3: every reported answer has an instance that is an answer. -/
theorem search_has_instance :
    ∀ a ∈ r1.answers, ∃ (σ : Valuation) (v : N), Coherent σ ∧ (σ ⊨ a.map) ∧
      Instance σ a.value v ∧ KicsLean.answersRaw positive.R.run v :=
  KicsLean.Refining.search_has_instance positive.R positive_good 1 _

/-! ## R1.2 The negative control `cyclic` -/

/-- **C1.** Exhaustive at the first round, with no answers; one node: the guard's binding
`(x.0, alias x)` is refused (below). -/
theorem cyclic_search :
    (cyclic.R.search 4).flags.exhaustive = true ∧ (cyclic.R.search 4).answers.length = 0 ∧
    (cyclic.R.search 4).perRound = [(1, 1, 0)] := by
  decide +kernel

/-- **C1, the rejecting path.** The guard of `x =:= succ x` binds `x` to `succ` and then aliases
`x.0` to `x`. The occurs check refuses the alias: `x.0` occurs in the term of `x`. -/
theorem cyclic_rejected_by_occurs :
    let D : KicsLean.DecisionMap := [(xId, .ctor 1 1)]
    D.occurs (.arg 0 xId) xId = true ∧ D.addBind (.arg 0 xId, .alias xId) = none ∧
    KicsLean.DecisionMap.addBinds [] [(xId, .ctor 1 1), (.arg 0 xId, .alias xId)] = none := by
  decide

/-- **O3 (light form).** Without the occurs check, the map extended by the alias is exactly
what `addAliasF` would have returned (its other branches don't apply): so the occurs check,
and nothing else, decides C1. The mutant search itself is not run: it would need a copy of
`addBinds`, `checkConstraint` and the probe in the test module. -/
theorem cyclic_alias_otherwise :
    let D : KicsLean.DecisionMap := [(xId, .ctor 1 1)]
    D.canon (.arg 0 xId) ≠ D.canon xId ∧ D.lookup (D.canon (.arg 0 xId)) = none := by
  decide

/-- **C2.** `cyclic` has no answer under any coherent valuation, at any fuel, without search:
finite ground terms have no solution of `x = succ x` (`KicsLean.N.L.unify_cycle`). Cyclic
rational trees are outside the specification. -/
theorem cyclic_no_answer (v : N) : ¬ KicsLean.answersRaw cyclic.R.run v := by
  rintro ⟨m, σ, hσ, hv⟩
  have hv' := sem_value hv
  change KicsLean.N.L.sem σ (cyclic.L m KicsLean.Supply.root).toRef = _ at hv'
  rw [toRef_cyclic] at hv'
  obtain ⟨hb, -⟩ := KicsLean.Bool.L.ensure.L_sound (R := KicsLean.N.L) (β := Nat) hv'
  rw [KicsLean.N.L.unify_cycle hσ] at hb
  cases hb

/-- **C3.** Absence, from the search alone: C1 and E2 (`Refining.not_answers_of_empty`), with
values surviving refinement (`sem_mono`). A user may cite this without C2. -/
theorem cyclic_absent (v : N) : ¬ KicsLean.answersRaw cyclic.R.run v :=
  KicsLean.Refining.not_answers_of_empty cyclic.R cyclic_good 4 _ cyclic_search.1
    (List.eq_nil_of_length_eq_zero cyclic_search.2.1) (fun σ _ _ _ h hv => sem_mono σ h hv) v

/-- **T5** (step E1, E1.4). C3 again, with no hypothesis about the type: values survive
refinement by the generated `MonoSem` instance of `N.L` (`N.L.instMonoSem`), and goodness is
the generated `cyclic.good`. -/
theorem cyclic_absent' (v : N) : ¬ KicsLean.answersRaw cyclic.R.run v :=
  KicsLean.Refining.not_answers_of_empty' cyclic.R cyclic.good 4 _ cyclic_search.1
    (List.eq_nil_of_length_eq_zero cyclic_search.2.1) v

example : KicsLean.MonoSem N.L N := N.L.instMonoSem

/-- No value is covered by any run of `cyclic`, exhaustive or not (S2 and C3). -/
theorem cyclic_not_covered (k budget : Nat) (v : N) : ¬ Covers (cyclic.R.search k budget) v :=
  fun h => cyclic_absent v (KicsLean.Refining.answers_of_covers cyclic.R cyclic_good k budget h)

/-- **C4.** Starved runs. `positive` needs 2 nodes per round and `cyclic` 1: budgets 0 and 1
starve `positive`, budget 0 starves `cyclic`. Each run reports `budgetCut`, is not exhaustive,
and `Refining.search` runs all three rounds of `search 4` (it stops early only on an
exhaustive round). The starved runs report no answer, so no value is covered: nothing is
claimed, positively or negatively. -/
theorem starved :
    let p0 := positive.R.search 4 0
    let p1 := positive.R.search 4 1
    let c0 := cyclic.R.search 4 0
    p0.flags.budgetCut = true ∧ p0.flags.exhaustive = false ∧ p0.answers.length = 0 ∧
      p0.perRound = [(1, 0, 0), (2, 0, 0), (4, 0, 0)] ∧
    p1.flags.budgetCut = true ∧ p1.flags.exhaustive = false ∧ p1.answers.length = 0 ∧
      p1.perRound = [(1, 1, 0), (2, 1, 0), (4, 1, 0)] ∧
    c0.flags.budgetCut = true ∧ c0.flags.exhaustive = false ∧ c0.answers.length = 0 ∧
      c0.perRound = [(1, 0, 0), (2, 0, 0), (4, 0, 0)] := by
  decide +kernel

/-- The smallest budgets that don't starve: `positive` finishes at 2 nodes, `cyclic` at 1. -/
theorem fed :
    (positive.R.search 4 2).flags.exhaustive = true ∧
    (cyclic.R.search 4 1).flags.exhaustive = true := by
  decide +kernel

/-- **C4, no claim.** A starved run covers nothing, so it supports no conclusion about `succ n`
(which is an answer, P6) or about anything else. -/
theorem starved_covers_nothing (v : N) : ¬ Covers (positive.R.search 4 1) v := by
  rintro ⟨a, ha, -⟩
  have h : (positive.R.search 4 1).answers.length = 0 := by decide +kernel
  rw [List.eq_nil_of_length_eq_zero h] at ha
  cases ha

/-! ## C5: finite grounding by a rigid call -/

/-- The identity on `Bool`, by cases, declared tier 2. -/
def idB : Bool → Bool
  | true => true
  | false => false

attribute [logic_rigid] idB

/-- A rigid identity on a free Boolean: the call narrows `b` to both constructors. -/
@[logic] def c5b : Bool := let b : Bool := free; idB b

/-- The values of Boolean answers (ground only). -/
abbrev bvalues := Constraints.bvalues

/-- **C5.** With fuel 1 and the default budget, the round is exhaustive with answers `false` and
`true`; at fuel 0 the rigid call is cut. A query with a tier 2 call gets no `R` (REPORT-3i C8),
so this uses `searchAt`. Contrast `Combinations.c5f`, a free Peano number under a rigid call,
which reports a narrowing cut at every fuel. -/
theorem c5b_exhausts :
    (KicsLean.searchAt c5b.L 1).flags.exhaustive = true ∧
    bvalues (KicsLean.searchAt c5b.L 1) = [some false, some true] ∧
    (KicsLean.searchAt c5b.L 0).flags.narrowingCut = true := by
  decide +kernel

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Tests.OpenAnswer.sem_positive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sem_positive

/-- info: 'Cleap.Tests.OpenAnswer.answers_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms answers_iff

/-- info: 'Cleap.Tests.OpenAnswer.search_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms search_sound

/-- info: 'Cleap.Tests.OpenAnswer.covers_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms covers_iff

/-- info: 'Cleap.Tests.OpenAnswer.answer_instances' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms answer_instances

/-- info: 'Cleap.Tests.OpenAnswer.search1_result' does not depend on any axioms -/
#guard_msgs in #print axioms search1_result

/-- info: 'Cleap.Tests.OpenAnswer.cyclic_search' does not depend on any axioms -/
#guard_msgs in #print axioms cyclic_search

/-- info: 'Cleap.Tests.OpenAnswer.cyclic_no_answer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms cyclic_no_answer

/-- info: 'Cleap.Tests.OpenAnswer.cyclic_absent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms cyclic_absent

/-- info: 'Cleap.Tests.OpenAnswer.cyclic_absent'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms cyclic_absent'

/-- info: 'Cleap.Tests.OpenAnswer.starved' does not depend on any axioms -/
#guard_msgs in #print axioms starved

/-- info: 'Cleap.Tests.OpenAnswer.c5b_exhausts' does not depend on any axioms -/
#guard_msgs in #print axioms c5b_exhausts

end Cleap.Tests.OpenAnswer
