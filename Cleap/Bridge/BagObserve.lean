import Cleap.Category
import KicsLean.CapsuleCount
library_module bridge

/-!
# Cleap.Bridge.BagObserve: what survives when multiplicity is forgotten (step REP1.3)

doc/TASK-REP1.md REP1.3; doc/NOTE-REPRESENTATION.md "Forgetting information has a different universal
property"; doc/DESIGN.md D24, D33.

`Bag.toMemSet` forgets how often a value occurs. An observation of bags is an observation of the sets
exactly when it doesn't tell bags with the same members apart (`factors_iff`). The observation of sets
is then `factor`, and it is the only one (`factor_unique`). It is made from the observation of bags by
the quotient's own eliminator, so nothing chooses a representative.

Tests of members survive (`Bag.any`, `Bag.isEmpty`), and their factors are the tests that `MemSet` has.
Length doesn't (`length_not_factors`), and no function gives the bag back (`no_way_back`).
-/

namespace KicsLean.Bag

variable {β Y : Type}

/-- **`h` gives the same on bags with the same members.** On lists, since every bag is one. -/
def Respects (h : Bag β → Y) : Prop :=
  ∀ l l' : List β, SameMembers l l' → h (ofList l) = h (ofList l')

/-- `f` is `h` after forgetting. -/
def FactorOf (h : Bag β → Y) (f : MemSet β → Y) : Prop := ∀ B : Bag β, f B.toMemSet = h B

/-- **The factor**, computed on any list of the members. -/
def factor (h : Bag β → Y) (hr : Respects h) : MemSet β → Y :=
  Quotient.lift (s := sameMembersSetoid β) (fun l => h (ofList l)) hr

theorem factor_spec (h : Bag β → Y) (hr : Respects h) : FactorOf h (factor h hr) := fun B => by
  induction B using Quotient.ind with
  | _ l => rfl

/-- **The two routes from a list agree**: to the set at once, or through the bag. -/
theorem factor_ofList (h : Bag β → Y) (hr : Respects h) (l : List β) :
    factor h hr (MemSet.ofList l) = h (ofList l) := rfl

/-- **There is one factor at most.** -/
theorem factor_unique {h : Bag β → Y} {f f' : MemSet β → Y} (hf : FactorOf h f) (hf' : FactorOf h f')
    (S : MemSet β) : f S = f' S := by
  induction S using Quotient.ind with
  | _ l => exact (hf (ofList l)).trans (hf' (ofList l)).symm

/-- **An observation survives exactly when equal membership implies equal results.** -/
theorem factors_iff (h : Bag β → Y) : (∃ f, FactorOf h f) ↔ Respects h :=
  ⟨fun ⟨f, hf⟩ l l' hl => (hf (ofList l)).symm.trans
    ((congrArg f (MemSet.ofList_eq_iff.mpr hl)).trans (hf (ofList l'))),
    fun hr => ⟨factor h hr, factor_spec h hr⟩⟩

/-- The condition on bags: the same members, as sets see them. -/
theorem respects_iff (h : Bag β → Y) :
    Respects h ↔ ∀ B B' : Bag β, (∀ v, B.toMemSet.Mem v ↔ B'.toMemSet.Mem v) → h B = h B' := by
  constructor
  · intro hr B B' hB
    induction B using Quotient.ind with
    | _ l => induction B' using Quotient.ind with
      | _ l' => exact hr l l' hB
  · exact fun hr l l' hl => hr (ofList l) (ofList l') hl

/-! ## What survives -/

/-- Whether some entry satisfies `p`. -/
def any (p : β → Bool) (B : Bag β) : Bool :=
  Quotient.lift (s := permSetoid β) (fun l => l.any p) (fun _ _ h => perm_any p h) B

theorem any_respects (p : β → Bool) : Respects (any p) := fun _ _ h => MemSet.any_congr p h

/-- **The factor of `Bag.any` is `MemSet.any`.** -/
theorem factor_any (p : β → Bool) (S : MemSet β) : factor (any p) (any_respects p) S = S.any p :=
  factor_unique (factor_spec _ _) (fun B => by
    induction B using Quotient.ind with
    | _ l => rfl) S

/-- Whether a bag is empty. -/
def isEmpty (B : Bag β) : Bool := !B.any fun _ => true

theorem isEmpty_respects : Respects (isEmpty (β := β)) := fun l l' h =>
  congrArg not (any_respects _ l l' h)

/-- **The factor of `Bag.isEmpty` is `MemSet.isEmpty`.** -/
theorem factor_isEmpty (S : MemSet β) : factor isEmpty isEmpty_respects S = S.isEmpty :=
  factor_unique (factor_spec _ _) (fun B => by
    induction B using Quotient.ind with
    | _ l => rfl) S

/-! ## What doesn't -/

/-- The number of entries. -/
def length (B : Bag β) : Nat :=
  Quotient.lift (s := permSetoid β) List.length (fun _ _ h => List.Perm.length_eq h) B

/-- **No observation of sets is the length**: a value and its duplicate have the same members. -/
theorem length_not_factors (x : β) : ¬ ∃ f, FactorOf (length (β := β)) f := fun h =>
  nomatch (factors_iff length).mp h [x] [x, x] (MemSet.ofList_eq_iff.mp (MemSet.ofList_dup x))

/-- **The bag doesn't come back**: a function that makes a bag for every set, by some choice of a list,
isn't the inverse of forgetting. -/
theorem no_way_back (x : β) : ¬ ∃ g : MemSet β → Bag β, ∀ B, g B.toMemSet = B := fun ⟨g, hg⟩ =>
  length_not_factors x ⟨fun S => (g S).length, fun B => congrArg length (hg B)⟩

/-! ## Axioms (pinned) -/

/-- info: 'KicsLean.Bag.factor' does not depend on any axioms -/
#guard_msgs in #print axioms factor
/-- info: 'KicsLean.Bag.factor_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms factor_unique
/-- info: 'KicsLean.Bag.factors_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms factors_iff
/-- info: 'KicsLean.Bag.length_not_factors' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms length_not_factors
/-- info: 'KicsLean.Bag.no_way_back' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms no_way_back

end KicsLean.Bag
