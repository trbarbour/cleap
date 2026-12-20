import Cleap.Tests.Rigid
import KicsLean.Grounding
open Cleap.Std (N)

/-!
# Cleap.Tests.Grounding: grounding a free variable for a tier 2 call (TASK-E1, E1.6, test T8)

A tier 2 call makes its arguments known: a free variable is narrowed, one constructor level per
fuel level (`KicsLean.known`). On a free `Bool` this finishes; on a free natural number it
leaves arbitrarily deep alternatives (DESIGN, "Tier 2 calls from logic code").

* T8a: a rigid identity on a free `Bool` exhausts, from fuel 1.
* T8b: a rigid identity on a free `N` reports `narrowingCut` at every tested fuel (0 to 8), and
  the theorem `idFree_never_exhaustive`: no fuel and no node budget gives an exhaustive round
  (`KicsLean.searchAt_known_hole_not_exhaustive`, transported to the generated `N.L`).
* T8c: `failed` against a free `N`, in both argument orders. Tier 2 makes its arguments known
  left to right, so `failed` first fails before the free argument is narrowed (exhaustive, no
  answer), while the free argument first is narrowed, and every branch then fails on
  `failed`, but the cut at the fuel limit remains (no answer, not exhaustive).
-/

namespace Cleap.Tests.Grounding

open Cleap.Tests

def idN (x : N) : N := x
def idB (x : Bool) : Bool := x
def firstN (x _y : N) : N := x

@[logic] def idFreeB : Bool := let x : Bool := free; idB x
@[logic] def idFree : N := let x : N := free; idN x

/-! ## T8a -/

#guard (KicsLean.searchAt idFreeB.L 0).flags.narrowingCut
#guard (List.range 8).all fun k => k = 0 ||
  let r := KicsLean.searchAt idFreeB.L k
  r.flags.exhaustive && r.answers.length = 2

/-! ## T8b -/

-- At fuel `k` the values `0 … k - 1` are found, and the round has a narrowing cut.
#guard (List.range 9).all fun k =>
  let r := KicsLean.searchAt idFree.L k
  r.flags.narrowingCut && !r.flags.exhaustive && r.answers.length = k

/-- The generated `N.L` reads `choice` and `cut` as the reference does (by transport). -/
theorem N.L.probesLikeN : KicsLean.ProbesLikeN N.L where
  choice D i ars alts hD := by
    show (KicsLean.Normalize.probe D (KicsLean.N.L.choice i ars (fun j => N.L.toRef (alts j)))).map
      N.L.ofRef = _
    rw [show KicsLean.N.L.choice i ars (fun j => N.L.toRef (alts j)) =
      (KicsLean.NonDet.choice i ars (fun j => N.L.toRef (alts j)) : KicsLean.N.L) from rfl,
      KicsLean.N.L.probesLikeN.choice D i ars _ hD]
    split
    · rfl
    · split <;> rfl
  cut _ := rfl

/-- **T8b.** No fuel and no node budget makes the rigid identity on a free `N` exhaustive. -/
theorem idFree_never_exhaustive (k budget : Nat) :
    (KicsLean.searchAt idFree.L k budget).flags.exhaustive = false :=
  KicsLean.searchAt_known_hole_not_exhaustive N.L.probesLikeN idFree.L _ _ (fun _ => rfl) k budget

/-- info: 'Cleap.Tests.Grounding.idFree_never_exhaustive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms idFree_never_exhaustive

/-! ## T8c: `failed` against a free argument, both orders -/

@[logic] def failFirst : N := let y : N := free; firstN failed y
@[logic] def freeFirst : N := let y : N := free; firstN y failed

#guard (List.range 6).all fun k =>
  let r := KicsLean.searchAt failFirst.L k
  r.answers.isEmpty && r.flags.exhaustive
#guard (List.range 6).all fun k =>
  let r := KicsLean.searchAt freeFirst.L k
  r.answers.isEmpty && r.flags.narrowingCut

end Cleap.Tests.Grounding
