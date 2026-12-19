import KicsLean.Graph

/-!
# Cleap.Bridge.G1Scratch: a domain not closed under merging (step G1, test T3)

doc/TASK-G1.md T3, X6. The merge lemma `KicsLean.Graph.glue_mem` takes the closure proof
`ClosedUnderGlue X A` as its premise; there is no merge lemma for an arbitrary domain. Here is a
domain whose premise cannot be discharged: the valuations whose roots `[0]` and `[1]` hold the
same term, merged along the interface whose one public root is `[0]`. Gluing the public part of
one member to the private part of another breaks the relation between the two roots, so

* the premise is false (`not_closed`): two members, `allAt 0` and `allAt 1`, glue to a valuation
  outside the domain;
* the direct attempt to merge inside the domain is pinned failing below: after the two glue
  rewrites the goal relates `σ` to `τ`, which no premise mentions;
* by contrast a typing context's admissible valuations constrain each root alone and are closed
  (`closedUnderGlue_admissible`); intersecting with them does not repair this domain
  (`not_closed_inter`).

A scratch test: nothing imports this module except the test collection.
-/

open KicsLean (Valuation ID)
open KicsLean.NegProjection (Interface)
open KicsLean.Graph (ClosedUnderGlue)

namespace Cleap.Bridge.G1Scratch

/-- The domain: roots `[0]` and `[1]` hold the same term. It relates two roots. -/
def SameRoots (σ : Valuation) : Prop := σ (.prog [0]) = σ (.prog [1])

/-- The interface whose one public root is `[0]`; `[1]` is private. -/
def X : Interface := ⟨[[0]]⟩

/-- The valuation holding the constant `c` everywhere. A member of `SameRoots`. -/
def allAt (c : Nat) : Valuation := fun _ => .app c []

theorem allAt_mem (c : Nat) : SameRoots (allAt c) := rfl

theorem mem_X : KicsLean.NegProjection.rootOf (.prog [0]) ∈ X.roots := .head _

theorem not_mem_X : KicsLean.NegProjection.rootOf (.prog [1]) ∉ X.roots := by
  intro h
  cases h with
  | tail _ h => cases h

/-- **T3**: the glue of two members is not a member. -/
theorem glue_not_mem : ¬ SameRoots (X.glue (allAt 0) (allAt 1)) := by
  unfold SameRoots
  rw [X.glue_public _ _ mem_X, X.glue_private _ _ not_mem_X]
  intro h
  cases h

/-- **T3, the merge lemma's premise cannot be discharged** for this domain. -/
theorem not_closed : ¬ ClosedUnderGlue X SameRoots :=
  fun h => glue_not_mem (h _ _ (allAt_mem 0) (allAt_mem 1))

/-- Intersecting with any domain `B` that holds both members, closed or not (a typing context's
admissible valuations, say), does not help: the glue of the two members still leaves. -/
theorem not_closed_inter {B : Valuation → Prop} (h0 : B (allAt 0)) (h1 : B (allAt 1)) :
    ¬ ClosedUnderGlue X (fun σ => B σ ∧ SameRoots σ) :=
  fun h => glue_not_mem (h _ _ ⟨h0, allAt_mem 0⟩ ⟨h1, allAt_mem 1⟩).2

/-! ## The pinned failure: merging inside the domain, attempted directly -/

/--
error: Type mismatch
  hσ
has type
  SameRoots σ
but is expected to have type
  σ (ID.prog [0]) = τ (ID.prog [1])
-/
#guard_msgs in
example (σ τ : Valuation) (hσ : SameRoots σ) (_hτ : SameRoots τ) :
    SameRoots (X.glue σ τ) := by
  unfold SameRoots
  rw [X.glue_public _ _ mem_X, X.glue_private _ _ not_mem_X]
  exact hσ

/-- info: 'Cleap.Bridge.G1Scratch.not_closed' does not depend on any axioms -/
#guard_msgs in #print axioms not_closed

end Cleap.Bridge.G1Scratch
