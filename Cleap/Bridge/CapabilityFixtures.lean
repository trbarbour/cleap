import Cleap.Bridge.Capability

/-!
# Cleap.Bridge.CapabilityFixtures: what `source` refuses (step S3, C2, C3, C5)

doc/TASK-S3.md, S3.0. Each fixture is a **true** theorem, proved here, that the old
registration (which read the term and the encoding off the theorem) would have accepted as
`source`, and that the fixed statement (G1) refuses. Each refusal is pinned.

* **C2.** `e2b` answers both bits. The term `zero` with the constant encoding pairs with it.
* **C3.** `coin` (`zero <|> one`) has the same observations as `e2b`'s tree but is another
  term: refused without an equivalence, accepted as `source` with one (G3).
* **C5.** The encoding that swaps the two bits is injective, onto and total, and `e2b`, being
  symmetric, pairs with it. It does not preserve constructors (law 4), so no faithful encoding
  can have it; an instance that lists the constructors in the wrong order to make law 4 hold is
  refused by the constructor check.

The pairings of C2 and C3 are then registered as `paired` (G3), and `#logic_capabilities`
prints them with their term and encoding. This module is imported by nothing else, so these
registrations stay here.
-/

namespace Cleap.Bridge.CapabilityFixtures

open Cleap.Source (Obs Val Ty Tm Total Derives Le)
open Cleap.Bridge

/-- Every bit is an answer of `e2b`. -/
theorem e2b_answers (b : Bit) : KicsLean.answersRaw e2b.L b :=
  (p2 b).mp ((Source.Examples.e2b_obs _).mpr (by cases b <;> simp [enc]))

/-! ## C2: a constant encoding -/

/-- The constant encoding. -/
def constEnc : Bit → Val .bit := fun _ => .zero

/-- **C2, true.** The term `zero` with the constant encoding pairs with `e2b`. -/
theorem c2_true : SourceLevelRaw (Tm.zero : Tm [] .bit) constEnc e2b.L :=
  fun b => ⟨fun _ => e2b_answers b, fun _ => ⟨.zero, .zero⟩⟩

/--
error: logic: `Cleap.Bridge.CapabilityFixtures.c2_true` does not state the capability `source` of `Cleap.Bridge.e2b`: the statement is fixed, with the context `Cleap.Bridge.e2b.ctx`, the term `source% Cleap.Bridge.e2b` and the registered encoding (doc/TASK-S3.md, G1; step N2); expected
  SourceLevel e2b.ctx
    ((Tm.zero.choice Tm.one).caseBit ((Tm.zero.choice Tm.one).caseBit Tm.zero Tm.one)
      ((Tm.zero.choice Tm.one).caseBit Tm.one Tm.zero))
    Faithful.enc e2b.L
A theorem about another term or encoding registers as `paired`; an equivalence with `source% Cleap.Bridge.e2b` gives the fixed statement (`Cleap.Bridge.SourceLevel.of_obs_iff`).
the parts can't be compared: the statements have different heads: `Cleap.Bridge.SourceLevelRaw` in the theorem's type, `Cleap.Bridge.SourceLevel` rebuilt here; the theorem's whole type:
  SourceLevelRaw Tm.zero constEnc e2b.L
-/
#guard_msgs in
attribute [logic_capability e2b source] c2_true

/-! ## C3: another tree with the same observations -/

/-- `coin` observes exactly the two bits. -/
theorem coin_obs (v : Val .bit) : Obs (Tm.coin : Tm [] .bit) v ↔ v = .zero ∨ v = .one := by
  constructor
  · rintro ⟨ht, -⟩
    exact Total.bit_iff.mp ht
  · rintro (rfl | rfl)
    · exact ⟨.zero, .choiceL .zero⟩
    · exact ⟨.one, .choiceR .one⟩

/-- **C3, true.** `coin` pairs with `e2b` under the registered encoding. -/
theorem c3_true : SourceLevelRaw (Tm.coin : Tm [] .bit) Faithful.enc e2b.L :=
  fun b => ((coin_obs _).trans (Source.Examples.e2b_obs _).symm).trans (p2 b)

/--
error: logic: `Cleap.Bridge.CapabilityFixtures.c3_true` does not state the capability `source` of `Cleap.Bridge.e2b`: the statement is fixed, with the context `Cleap.Bridge.e2b.ctx`, the term `source% Cleap.Bridge.e2b` and the registered encoding (doc/TASK-S3.md, G1; step N2); expected
  SourceLevel e2b.ctx
    ((Tm.zero.choice Tm.one).caseBit ((Tm.zero.choice Tm.one).caseBit Tm.zero Tm.one)
      ((Tm.zero.choice Tm.one).caseBit Tm.one Tm.zero))
    Faithful.enc e2b.L
A theorem about another term or encoding registers as `paired`; an equivalence with `source% Cleap.Bridge.e2b` gives the fixed statement (`Cleap.Bridge.SourceLevel.of_obs_iff`).
the parts can't be compared: the statements have different heads: `Cleap.Bridge.SourceLevelRaw` in the theorem's type, `Cleap.Bridge.SourceLevel` rebuilt here; the theorem's whole type:
  SourceLevelRaw Tm.coin Faithful.enc e2b.L
-/
#guard_msgs in
attribute [logic_capability e2b source] c3_true

/-- The hand-proved equivalence of G3: `coin` and the term read from `e2b` observe alike. -/
theorem coin_equiv (v : Val .bit) : Obs (Tm.coin : Tm [] .bit) v ↔ Obs (source% e2b) v := by
  rw [ExtractTests.x1_e2b, coin_obs, Source.Examples.e2b_obs]

/-- **C3, accepted with the equivalence (G3).** -/
@[logic_capability e2b source replaces Cleap.Bridge.e2b_source]
theorem c3_source : SourceLevel e2b.ctx (source% e2b) Faithful.enc e2b.L :=
  SourceLevel.of_obs_iff coin_equiv
    (SourceLevel.of_raw (KicsLean.answers_iff_raw_of_noData e2b_noData _) c3_true)

/-! ## C5: the swapped encoding -/

/-- The encoding that swaps the two bits. -/
def swapEnc : Bit → Val .bit
  | .zero => .one
  | .one => .zero

theorem swapEnc_injective {x y : Bit} (h : swapEnc x = swapEnc y) : x = y := by
  cases x <;> cases y <;> first | rfl | cases h

theorem swapEnc_onto {v : Val .bit} (h : Total v) : ∃ b, swapEnc b = v := by
  rcases Total.bit_iff.mp h with rfl | rfl
  · exact ⟨.one, rfl⟩
  · exact ⟨.zero, rfl⟩

theorem swapEnc_total (b : Bit) : Total (swapEnc b) := by cases b <;> constructor

/-- **C5.** The swap does not preserve the constructors of `Bit` (law 4), so no faithful
encoding of `Bit` that lists its constructors in the reader's order is the swap. -/
theorem swapEnc_not_preserves : ¬ Preserves .bit ((Bit.zero, Bit.one) : Ctors Bit .bit) swapEnc :=
  fun h => nomatch h.1

/-- **C5, true.** `e2b` is symmetric, so it pairs with the swap. -/
theorem c5_true : SourceLevelRaw (source% e2b) swapEnc e2b.L := by
  intro b
  rw [ExtractTests.x1_e2b, Source.Examples.e2b_obs]
  exact iff_of_true (by cases b <;> simp [swapEnc]) (e2b_answers b)

/--
error: logic: `Cleap.Bridge.CapabilityFixtures.c5_true` does not state the capability `source` of `Cleap.Bridge.e2b`: the statement is fixed, with the context `Cleap.Bridge.e2b.ctx`, the term `source% Cleap.Bridge.e2b` and the registered encoding (doc/TASK-S3.md, G1; step N2); expected
  SourceLevel e2b.ctx
    ((Tm.zero.choice Tm.one).caseBit ((Tm.zero.choice Tm.one).caseBit Tm.zero Tm.one)
      ((Tm.zero.choice Tm.one).caseBit Tm.one Tm.zero))
    Faithful.enc e2b.L
A theorem about another term or encoding registers as `paired`; an equivalence with `source% Cleap.Bridge.e2b` gives the fixed statement (`Cleap.Bridge.SourceLevel.of_obs_iff`).
the parts can't be compared: the statements have different heads: `Cleap.Bridge.SourceLevelRaw` in the theorem's type, `Cleap.Bridge.SourceLevel` rebuilt here; the theorem's whole type:
  SourceLevelRaw
    ((Tm.zero.choice Tm.one).caseBit ((Tm.zero.choice Tm.one).caseBit Tm.zero Tm.one)
      ((Tm.zero.choice Tm.one).caseBit Tm.one Tm.zero))
    swapEnc e2b.L
-/
#guard_msgs in
attribute [logic_capability e2b source] c5_true

/-- A second two-constant type, whose faithful encoding is written with the swap. -/
inductive Bit2 where
  | zero
  | one

/-- The swap for `Bit2`. -/
def swap2 : Bit2 → Val .bit
  | .zero => .one
  | .one => .zero

/-- An instance that satisfies all four laws by listing the constructors backwards. -/
instance swappedInstance : Faithful Bit2 .bit where
  enc := swap2
  injective {x y} h := by cases x <;> cases y <;> first | rfl | cases h
  onto h := by
    rcases Total.bit_iff.mp h with rfl | rfl
    · exact ⟨.one, rfl⟩
    · exact ⟨.zero, rfl⟩
  total b := by cases b <;> constructor
  ctors := (Bit2.one, Bit2.zero)
  preserves := ⟨rfl, rfl⟩

/--
error: logic: the faithful encoding
  swappedInstance
lists
  Bit2.one
where the reader reads `Cleap.Bridge.CapabilityFixtures.Bit2.zero`: its constructors must be Cleap.Bridge.CapabilityFixtures.Bit2.zero, Cleap.Bridge.CapabilityFixtures.Bit2.one in this order (doc/TASK-S3.md, G2)
-/
#guard_msgs in
#logic_encoding Bit2

/-- info: Bit: faithful encoding instFaithfulBitBit as Ty.bit; constructors Cleap.Bridge.Bit.zero, Cleap.Bridge.Bit.one read by the reader as the source constructors -/
#guard_msgs in
#logic_encoding Bit

/-! ## G3: the refused pairings register as `paired` -/

attribute [logic_capability e2b paired] c2_true

/--
info: Cleap.Bridge.e2b:
  iterates: proved by Cleap.Bridge.e2b.R (Refining.refines); axioms: none
  good: proved by Cleap.Bridge.e2b.good (generated); axioms: propext + Quot.sound
  exact: proved by KicsLean.Capability.exact_of (iterates, good); axioms: propext + Quot.sound
  source: proved by Cleap.Bridge.CapabilityFixtures.c3_source (registered); axioms: propext + Quot.sound
  paired with a supplied specification: Cleap.Bridge.CapabilityFixtures.c2_true (registered), not `source`; term: Tm.zero; encoding: constEnc
  reading: binding
  rigid callees: none
  axioms of Cleap.Bridge.e2b.R: none; computational: none
-/
#guard_msgs in
#logic_capabilities e2b

/-! ## Pinned assumptions -/

/-- info: 'Cleap.Bridge.CapabilityFixtures.c2_true' depends on axioms: [propext] -/
#guard_msgs in #print axioms c2_true

/-- info: 'Cleap.Bridge.CapabilityFixtures.c3_source' depends on axioms: [propext] -/
#guard_msgs in #print axioms c3_source

/-- info: 'Cleap.Bridge.CapabilityFixtures.c5_true' depends on axioms: [propext] -/
#guard_msgs in #print axioms c5_true

/-- info: 'Cleap.Bridge.CapabilityFixtures.swapEnc_not_preserves' does not depend on any axioms -/
#guard_msgs in #print axioms swapEnc_not_preserves

end Cleap.Bridge.CapabilityFixtures
