/-!
# Cleap.Tests.REP5Calibration: when one test decides a conversion (step REP5.1)

doc/TASK-REP5.md, REP5.1; doc/NOTE-YONEDA.md section 4. Two types with two values each, written apart, and an
eliminator for each.

* **Inputs**: an arbitrary function `f : Side → Code`. Nothing says that it has an inverse.
* **Legal substitutions**: any type of results, and any result for each branch.
* **Observation**: the result, with ordinary equality.
* **Reconstruction**: `pickCode_rebuilds`. Eliminated with its own two values, a code gives itself back.

`keeps_iff`: `f` preserves all observations if and only if it is `straight` at each point. One observation is enough,
with any two results that differ (`keeps_of_labels`). The crossed function has an inverse and commutes with every
function after the result, and fails that observation: neither property mentions which branch is which.
-/

namespace Cleap.Tests.REP5Calibration

inductive Side where
  | left
  | right
  deriving DecidableEq

inductive Code where
  | c0
  | c1
  deriving DecidableEq

def pickSide {R : Type} : Side → R → R → R
  | .left, l, _ => l
  | .right, _, r => r

def pickCode {R : Type} : Code → R → R → R
  | .c0, l, _ => l
  | .c1, _, r => r

/-- The intended conversion, given apart from the eliminators. -/
def straight : Side → Code
  | .left => .c0
  | .right => .c1

def crossed : Side → Code
  | .left => .c1
  | .right => .c0

/-- `f` preserves every observation. -/
def Keeps (f : Side → Code) : Prop := ∀ (R : Type) (s : Side) (l r : R), pickCode (f s) l r = pickSide s l r

/-- **The generic observation**: the results are the codes themselves. -/
theorem pickCode_rebuilds (c : Code) : pickCode c .c0 .c1 = c := by cases c <;> rfl

theorem pickSide_straight (s : Side) : pickSide s .c0 .c1 = straight s := by cases s <;> rfl

theorem straight_keeps : Keeps straight := fun _ s _ _ => by cases s <;> rfl

/-- **To preserve all observations is to be the intended conversion.** `f` is any function. The step from left to right
is the one that uses the generic observation: the law at `R := Code`. -/
theorem keeps_iff (f : Side → Code) : Keeps f ↔ ∀ s, f s = straight s := by
  constructor
  · intro h s
    exact (pickCode_rebuilds (f s)).symm.trans ((h Code s .c0 .c1).trans (pickSide_straight s))
  · intro h R s l r
    rw [h s]
    exact straight_keeps R s l r

/-- Any two results that differ do as well. -/
theorem keeps_of_labels {R : Type} {x y : R} (hxy : x ≠ y) (f : Side → Code)
    (h : ∀ s, pickCode (f s) x y = pickSide s x y) : Keeps f := by
  refine (keeps_iff f).mpr fun s => ?_
  have h := h s
  cases s <;> cases hf : f _ <;> rw [hf] at h
  · rfl
  · exact absurd h.symm hxy
  · exact absurd h hxy
  · rfl

/-- With equal results in both branches nothing is tested. -/
theorem equal_labels {R : Type} (f : Side → Code) (s : Side) (x : R) : pickCode (f s) x x = pickSide s x x := by
  cases s <;> cases f _ <;> rfl

/-! ## The crossed function -/

/-- It has an inverse. -/
theorem crossed_inverse : ∃ g : Code → Side, (∀ s, g (crossed s) = s) ∧ ∀ c, crossed (g c) = c :=
  ⟨fun | .c0 => .right | .c1 => .left, fun s => by cases s <;> rfl, fun c => by cases c <;> rfl⟩

/-- It commutes with every function after the result, as every conversion does. -/
theorem natural (f : Side → Code) {R R' : Type} (g : R → R') (s : Side) (l r : R) :
    g (pickCode (f s) l r) = pickCode (f s) (g l) (g r) := by cases f s <;> rfl

/-- **And it isn't the conversion**: two different labels show it. -/
theorem crossed_fails : ¬ Keeps crossed := fun h => nomatch (keeps_iff crossed).mp h .left
example : pickCode (crossed .left) false true = true ∧ pickSide .left false true = false := ⟨rfl, rfl⟩

/-- info: 'Cleap.Tests.REP5Calibration.keeps_iff' does not depend on any axioms -/
#guard_msgs in #print axioms keeps_iff
/-- info: 'Cleap.Tests.REP5Calibration.keeps_of_labels' does not depend on any axioms -/
#guard_msgs in #print axioms keeps_of_labels

end Cleap.Tests.REP5Calibration
