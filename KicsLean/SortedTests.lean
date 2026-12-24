import KicsLean.SortCounterexample
import KicsLean.SortedSearch

/-!
# KicsLean.SortedTests: pair-typed variables and a nested product (step R2, Z14)

doc/TASK-R2.md, R2.3, Z14. Concrete runs, checked by the kernel (`decide +kernel`), with their
instances from the well-typed instance theorem (Z13).

* **Z14a, a free pair.** `p := free` at `N × N`. The run reports one answer, the open hole `p`.
  The untyped model `DecisionMap.model` of steps 2c–3i gives `p` the term `app 0 []`, which is
  not a pair: under it the answer has **no** value (`freePair_untyped_fails`). The well-typed model
  gives `p` the witness `(0, 0)` (`freePair_wellTyped`). This is the per-type-witness gap of
  REVIEW-24-36 §2 in its smallest form: one variable, no alias.
* **Z14b, a nested product with a repeated field.** `(p =:= (x, x)) &> (p, x)`, with `p` a pair
  and `x` a number. One answer, `((x, x), x)`; its map is compatible (Z13) and its instance is
  `((0, 0), 0)`.
* **Z14c, the counterexample is typed, its map is not compatible.** `(hole i, hole j)` at
  `N × (N × N)` is a typed term under `Γx`, and probes to a value under step R1's map `D`. Z12
  does not apply, because `D` is not compatible (`x4`), and indeed the value has no instance
  under any coherent valuation satisfying `D` (`z14c_no_instance`).
-/

namespace KicsLean.SortedTests

open KicsLean
-- The unifiers for lists and pairs have no proved laws: tests only (KicsLean/Lifted.lean).
open scoped KicsLean.Unverified

/-- A constraint whose bindings the checker accepts is typed. -/
theorem constraintOK_of_check {Γ : TypingCtx} {bs : Binds}
    (h : (bs.all fun b => decisionOKB Γ b.1 b.2) = true) : ConstraintOK Γ (.bind bs) := by
  intro b hb
  simp only [List.all_eq_true] at h
  exact (decisionOKB_iff Γ b.1 b.2).mp (h b hb)

/-! ## Z14a: a free pair -/

/-- The context: the root path `[]` is a pair of numbers. -/
def Γp : TypingCtx := fun p => if p = [] then some (.data (.prod .nat .nat)) else none

/-- `p := free` at `N × N`. -/
def freePair : Program (Pair.L N.L N.L) := fun _ s => free s

theorem freePair_typed (n : Nat) :
    TermTyping.Typed Γp (freePair n Supply.root) :=
  Pair.L.Typed.hole (by decide)

/-- The run: one answer, the open hole, under the empty map. -/
theorem freePair_run :
    ((searchAt freePair 1).answers.map fun a => (a.map, (a.value matches .hole (.prog []))))
      = [([], Bool.true)] ∧
    (searchAt freePair 1).flags.exhaustive = Bool.true := by
  decide +kernel

/-- The untyped model of steps 2c–3i gives the open pair `app 0 []`: no value. -/
theorem freePair_untyped_fails :
    Semantics.sem (DecisionMap.model []) (Pair.L.hole (α := N.L) (β := N.L) (.prog [])) =
      .fail := by
  decide +kernel

/-- **Z14a.** The well-typed model gives it the witness `(0, 0)`. -/
theorem freePair_wellTyped :
    Semantics.sem (smodel Γp []) (Pair.L.hole (α := N.L) (β := N.L) (.prog [])) =
      .value (0, 0) := by
  decide +kernel

/-- Z14a through the theorem: every answer of the run has an instance under its joint model. -/
theorem freePair_instances :
    ∀ a ∈ (searchAt freePair 1).answers, ∃ v, Coherent (smodel Γp a.map) ∧
      (smodel Γp a.map ⊨ a.map) ∧ Instance (smodel Γp a.map) a.value v :=
  searchAt_has_instance_wellTyped freePair 1 _ (freePair_typed 1) (by
    intro a ha
    exact DecisionMap.wellScoped_sound (by revert a; decide +kernel))

/-! ## Z14b: a nested product with a repeated field -/

/-- The pair variable `p`. -/
def pId : ID := .prog [0]
/-- The number variable `x`. -/
def xId : ID := .prog [1]

/-- `p` is a pair of numbers, `x` a number. -/
def Γn : TypingCtx := fun p =>
  if p = [0] then some (.data (.prod .nat .nat))
  else if p = [1] then some (.data .nat) else none

/-- `(p =:= (x, x)) &> (p, x)`. -/
def nested : Program (Pair.L (Pair.L N.L N.L) N.L) := fun n _ =>
  ensure.L n (unify [2] (Pair.L.hole (α := N.L) (β := N.L) pId) (.mk (.hole xId) (.hole xId)))
    (.mk (.hole pId) (.hole xId))

/-- The bindings `=:=` emits: `p` a pair whose two fields alias `x`. -/
def nestedBinds : Binds :=
  [(pId, .ctor 0 2), (.arg 0 pId, .alias xId), (.arg 1 pId, .alias xId)]

/-- The term, unfolded: one guard over the result. -/
theorem nested_eq (n : Nat) :
    nested n Supply.root = .guard (.prog [2]) (.bind nestedBinds) (.mk (.hole pId) (.hole xId)) := by
  cases n <;> rfl

theorem nested_typed (n : Nat) : TermTyping.Typed Γn (nested n Supply.root) := by
  rw [nested_eq]
  exact Pair.L.Typed.guard (constraintOK_of_check (by decide))
    (.mk (Pair.L.Typed.hole (by decide)) (N.L.Typed.hole (by decide)))

/-- The run: one answer `((x, x), x)`, exhaustive. -/
theorem nested_run :
    ((searchAt nested 1).answers.map fun a =>
        (a.value matches .mk (.mk (.hole (.prog [1])) (.hole (.prog [1]))) (.hole (.prog [1]))))
      = [Bool.true] ∧
    (searchAt nested 1).flags.exhaustive = Bool.true := by
  decide +kernel

/-- Every reported map is well-scoped and compatible (checked on the run; Z13 proves the
second for every round). -/
theorem nested_maps :
    ((searchAt nested 1).answers.all fun a =>
      a.map.wellScoped && compatibleB Γn a.map) = Bool.true := by
  decide +kernel

/-- **Z14b.** Every answer of the run has an instance under the joint model of its map. -/
theorem nested_instances :
    ∀ a ∈ (searchAt nested 1).answers, ∃ v, Coherent (smodel Γn a.map) ∧
      (smodel Γn a.map ⊨ a.map) ∧ Instance (smodel Γn a.map) a.value v :=
  searchAt_has_instance_wellTyped nested 1 _ (nested_typed 1) (by
    intro a ha
    apply DecisionMap.wellScoped_sound
    have := nested_maps
    simp only [List.all_eq_true, Bool.and_eq_true] at this
    exact (this a ha).1)

/-- The instance is `((0, 0), 0)`: the repeated field reads one completion. -/
theorem nested_value :
    ((searchAt nested 1).answers.map fun a =>
      Semantics.sem (smodel Γn a.map) a.value) = [.value ((0, 0), 0)] := by
  decide +kernel

/-! ## Z14c: the counterexample is typed, and its map is rejected -/

open SortCounterexample in
/-- `(hole i, hole j)` at `N × (N × N)`. -/
def tx : Pair.L N.L (Pair.L N.L N.L) := .mk (.hole i) (.hole j)

open SortCounterexample in
theorem z14c_typed : TermTyping.Typed Γx tx :=
  Pair.L.Typed.mk (N.L.Typed.hole (by decide)) (Pair.L.Typed.hole (by decide))

open SortCounterexample in
/-- Under step R1's map the term probes to a value. -/
theorem z14c_probe : Normalize.probe D tx = .value (.mk (.hole j) (.hole j)) := rfl

open SortCounterexample in
/-- **Z14c.** The theorem does not apply (`D` is not compatible, `x4`), and the value has no
instance under any coherent valuation satisfying `D`. -/
theorem z14c_no_instance : ¬ Compatible Γx D ∧
    ∀ (σ : Valuation) (v : Nat × (Nat × Nat)), (σ ⊨ D) →
      ¬ Instance σ (Pair.L.mk (α := N.L) (β := Pair.L N.L N.L) (.hole j) (.hole j)) v := by
  refine ⟨x4.2, fun σ v hs hi => ?_⟩
  have h : σ i = σ j := by
    have := hs (i, .alias j) (List.mem_singleton.mpr rfl)
    simpa [Decision.holds] using this
  simp only [Instance, Semantics.sem, Pair.L.sem] at hi
  cases h1 : N.L.decode (σ j) with
  | none =>
    simp [N.L.sem, h1, Sem.ofOption, Sem.seq2] at hi
  | some w =>
    cases h2 : Pair.L.decode (α := N.L) (β := N.L) (σ j) with
    | none => simp [N.L.sem, h1, h2, Sem.ofOption, Sem.seq2, Sem.map] at hi
    | some w' => exact x3 (σ j) ⟨by simp [h1], by simp [h2]⟩

/-- info: 'KicsLean.SortedTests.nested_instances' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms nested_instances

/-- info: 'KicsLean.SortedTests.nested_value' does not depend on any axioms -/
#guard_msgs in #print axioms nested_value

/-- info: 'KicsLean.SortedTests.freePair_untyped_fails' does not depend on any axioms -/
#guard_msgs in #print axioms freePair_untyped_fails

/-- info: 'KicsLean.SortedTests.z14c_no_instance' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms z14c_no_instance

end KicsLean.SortedTests
