import Cleap.Bridge.BagObserve

/-!
# Cleap.Tests.BagObserve: a value and its duplicate (step REP1.3, test T5)

doc/TASK-REP1.md T5; `Cleap/Bridge/BagObserve.lean`.
-/

namespace Cleap.Tests.BagObserve

open KicsLean

/-- One answer, and the same answer twice: the two ways of `false <|> false`. -/
def once : Bag Bool := .ofList [false]
def twice : Bag Bool := .ofList [false, false]

/-- As sets they are one. -/
theorem same_set : once.toMemSet = twice.toMemSet := MemSet.ofList_dup false

/-- Members and emptiness are seen on either side of forgetting, and by both routes from a list. -/
example : once.any (· == false) = twice.any (· == false) ∧ once.isEmpty = twice.isEmpty := ⟨rfl, rfl⟩
example : (Bag.factor Bag.isEmpty Bag.isEmpty_respects) (MemSet.ofList [false, false]) = twice.isEmpty :=
  rfl
example (p : Bool → Bool) (l : List Bool) :
    (MemSet.ofList l).any p = (Bag.ofList l).toMemSet.any p ∧ (MemSet.ofList l).any p = (Bag.ofList l).any p :=
  ⟨rfl, rfl⟩

/-- Another function that is `isEmpty` after forgetting is `MemSet.isEmpty`, however it was written. -/
example (f : MemSet Nat → Bool) (h : Bag.FactorOf Bag.isEmpty f) (S : MemSet Nat) : f S = S.isEmpty :=
  (Bag.factor_unique h (Bag.factor_spec _ Bag.isEmpty_respects) S).trans (Bag.factor_isEmpty S)

/-- The lengths differ, so no function of the set is the length. -/
theorem lengths : once.length = 1 ∧ twice.length = 2 := ⟨rfl, rfl⟩
example : ¬ ∃ f : MemSet Bool → Nat, ∀ B : Bag Bool, f B.toMemSet = B.length := Bag.length_not_factors false

/-- The hypothesis can't be left out: `length` doesn't respect membership. -/
example : ¬ Bag.Respects (Bag.length (β := Bool)) := fun h =>
  Bag.length_not_factors false ((Bag.factors_iff _).mpr h)

/-- **Listing the set again doesn't bring the count back**: whatever list `g` takes, one of the two bags
isn't returned. -/
example (g : MemSet Bool → Bag Bool) : g once.toMemSet ≠ once ∨ g twice.toMemSet ≠ twice := by
  rcases Decidable.em ((g once.toMemSet).length = 1) with h | h
  · exact .inr fun h' => by rw [← same_set] at h'; rw [h'] at h; exact absurd h (by decide)
  · exact .inl fun h' => h (by rw [h']; rfl)

end Cleap.Tests.BagObserve
