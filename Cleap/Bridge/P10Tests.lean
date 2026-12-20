import Cleap.Bridge.PairRunP8
import Cleap.Meta.PairGen
import Cleap.Std.Prod
open Cleap.Std (N)

/-!
# Cleap.Bridge.P10Tests: generated evidence for a pair result, and a control on the bound (step P10)

doc/TASK-P10.md G3, G4, G5, I1. Test module.

* **G3, I1**: one `@[logic]` declaration with a pair result and a guard on a number root. Goodness,
  the branching bound, the order and key consistency are generated, by the walks that serve a scalar
  result, with the product owner's facts (`Cleap.Std.ProdGen`, `Cleap.Std.ProdDemand`).
  Certification is assembled from the generated goodness and typing; nothing is by hand.
* **G4**: a pair program with a choice above the pair whose two alternatives post different atoms
  under one guard key. The owner's `posts` (J2) follows the valuation's selection: it lists the
  selected alternative's atom only, so key consistency holds.
* **G5**: the same program, with `posts` replaced by the union over both alternatives, as a
  definition beside (not an instance): key consistency fails, and the theorem names both payloads.
  This is why `posts` follows selection.
-/

namespace Cleap.Bridge.P10Tests

open KicsLean Cleap.Bridge Cleap.Tests Cleap.Bridge.PairRunP8

/-! ## G3, I1: a pair-valued query with a guard on a number root -/

/-- `x ≤ 3 &> (x, x)` for a free number `x`. -/
@[logic] def pairG3 : N × N := let x : N := free; atom!(x ≤ 3) &> (x, x)

/--
info: Cleap.Bridge.P10Tests.pairG3:
  iterates: proved by Cleap.Bridge.P10Tests.pairG3.R (Refining.refines); axioms: none
  good: proved by Cleap.Bridge.P10Tests.pairG3.good (generated); axioms: propext + Quot.sound
  exact: unsupported: the lifted type has no lawful probe
  source: unsupported: no paired source theorem (step S2's bridge)
  reading: joint (`Cleap.Bridge.P10Tests.pairG3.L` may post an atom)
  rigid callees: none
  axioms of Cleap.Bridge.P10Tests.pairG3.R: none; computational: none
-/
#guard_msgs in #logic_capabilities pairG3

/--
info: pairG3: bounded: pairG3.alts
-/
#guard_msgs in #logic_alts pairG3

/--
info: pairG3: keys: pairG3.L.keys; key consistency: pairG3.keyCons
-/
#guard_msgs in #logic_keys pairG3

/--
info: pairG3: typed: pairG3.typed; not conserving: pair result: typed source correspondence is available directly (`SourceLevel` against typed answers); the conversion from raw answers lacks conservation (no `Conserves` instance for a pair)
-/
#guard_msgs in #logic_typing pairG3

/--
info: Cleap.Bridge.P10Tests.pairG3:
  certified: proved by Cleap.Bridge.Certified.of_good_typed (Cleap.Bridge.P10Tests.pairG3.good, Cleap.Bridge.P10Tests.pairG3.typed), derived; typed certification: the conjunction with typing (`Cleap.Bridge.P10Tests.pairG3.typed`, generated)
  covered: unsupported: no coverage theorem registered at `Cleap.Bridge.defaultSchedule`; the schedule's evidence is registered, so a derivation gives one (`#logic_derive_claims` for a generated query; `Cleap.Bridge.coversObs_of_run` for each observation)
  sound: unsupported: no source soundness theorem registered (the soundness direction of the bridge with soundness of the search gives one, `Cleap.Bridge.SourceSound.of_semA`)
  certified and covered: not derived: needs both claims
-/
#guard_msgs in #logic_claims pairG3

/-! ## G4: posts follow the valuation's selection -/

/-- The decision above the pair. -/
def bI : ID := .prog [2]

/-- `x ≤ 0`'s twin with another payload: `-x + 2 ≤ 0`. -/
def ge2 (z : ID) : LinAtom := ⟨[(z, -1)], 2, .le⟩

/-- The two alternatives: one guard key `gA`, two payloads. -/
def g4Alts : Nat → NP
  | 0 => .guard gA (.atom (ge1 xI)) diagX
  | _ => .guard gA (.atom (ge2 xI)) diagX

/-- **The program of G4**: a choice on `bI` above the pair. -/
def g4T : NP := .choice bI [0, 1] g4Alts

/-- The payload of alternative `k`. -/
def g4Atom : Nat → LinAtom
  | 0 => ge1 xI
  | _ => ge2 xI

/-- **G4.** At a valuation, the pair's posts are the selected alternative's atom only. -/
theorem g4_posts (σ : Valuation) :
    DemandBound.posts (β := N × N) σ g4T =
      match choose σ bI [0, 1] with
      | some k => [(gA, g4Atom k)]
      | none => [] := by
  show Cleap.Std.ProdDemand.posts σ (.choice bI [0, 1] g4Alts) = _
  simp only [Cleap.Std.ProdDemand.posts]
  cases choose σ bI [0, 1] with
  | none => rfl
  | some k =>
    cases k with
    | zero => show (gA, ge1 xI) :: (if (ge1 xI).truth σ then _ else []) = _; split <;> rfl
    | succ _ => show (gA, ge2 xI) :: (if (ge2 xI).truth σ then _ else []) = _; split <;> rfl

/-- **G4.** Key consistency holds at every valuation. -/
theorem g4_keyCons (σ : Valuation) : KeyCons (β := N × N) σ g4T := by
  intro g a a'
  rw [g4_posts]
  cases choose σ bI [0, 1] with
  | none => intro h; exact nomatch h
  | some k =>
    intro h h'
    simp only [List.mem_singleton, Prod.mk.injEq] at h h'
    rw [h.2, h'.2]

/-! ## G5: the union over both alternatives breaks key consistency -/

/-- `posts` replaced by the union over the two alternatives of a choice (a definition beside,
not an instance): every alternative's atoms, whatever the valuation selects. -/
def unionPosts : NP → List (ID × LinAtom)
  | .choice _ _ alts => unionPosts (alts 0) ++ unionPosts (alts 1)
  | .guard g (.atom a) x => (g, a) :: unionPosts x
  | .guard _ (.bind _) x => unionPosts x
  | _ => []

/-- **G5.** Under the union, key `gA` carries two payloads, `ge1 xI` and `ge2 xI`: key
consistency fails. -/
theorem g5_clash :
    (gA, ge1 xI) ∈ unionPosts g4T ∧ (gA, ge2 xI) ∈ unionPosts g4T ∧ ge1 xI ≠ ge2 xI ∧
      ¬ ∀ g a a', (g, a) ∈ unionPosts g4T → (g, a') ∈ unionPosts g4T → a = a' := by
  have h1 : (gA, ge1 xI) ∈ unionPosts g4T := by decide
  have h2 : (gA, ge2 xI) ∈ unionPosts g4T := by decide
  have hne : ge1 xI ≠ ge2 xI := by decide
  exact ⟨h1, h2, hne, fun h => hne (h _ _ _ h1 h2)⟩

/--
info: Cleap.Bridge.P10Tests.g5_clash :
  (gA, ge1 xI) ∈ unionPosts g4T ∧
    (gA, ge2 xI) ∈ unionPosts g4T ∧
      ge1 xI ≠ ge2 xI ∧ ¬∀ (g : ID) (a a' : LinAtom), (g, a) ∈ unionPosts g4T → (g, a') ∈ unionPosts g4T → a = a'
-/
#guard_msgs in #check g5_clash

/--
info: 'Cleap.Bridge.P10Tests.g4_keyCons' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms g4_keyCons
/--
info: 'Cleap.Bridge.P10Tests.g5_clash' depends on axioms: [propext]
-/
#guard_msgs in #print axioms g5_clash

end Cleap.Bridge.P10Tests
