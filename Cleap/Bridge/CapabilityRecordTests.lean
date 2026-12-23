import Cleap.Bridge.Capability
import Cleap.Bridge.Paired
import Cleap.Meta.AuditChecks

/-!
# The capability record (step B1: O1, O2, E1, E2)

Fixtures inside the main environment: one declared axiom (O1, listed in `fixtureAxioms` and
checked by rule R10) and two proofs that use `Classical.choice` on purpose (E1, E3, listed in
`deliberate` and accepted by rule R9 as permanent test subjects).

* **O1.** Before step B1, `source` asked only that a declaration named `q.ctx` exist. For
  `lamQ2`, where the lifter declines a context (a logic variable inside a lambda), a hand
  `def lamQ2.ctx` and a `lamQ2.typed` of the expected type passed both checks; the statement
  then failed later, in the reader. Now the lifter records the origin of each context
  (`ctxOriginExt`, R2) and `source` is refused with the lifter's reason.
* **O2.** A hand-written proof of the fixed statement `q.typed`, for a query whose context was
  generated and whose typing the generator leaves alone (turned off: `set_option cleap.typing
  false`; it declined pair scrutinees such as `e5`'s until step P1.3), is accepted
  and listed as evidence.
* **E1.** The same query with a typing proof that uses `Classical.choice`: the profile of
  `source` is classical, though the pairing needs only `propext` and `Quot.sound`. Before
  step B1 the report showed the pairing's profile only.
* **E2.** A checked conditional read through a `CheckedOp` instance: the instance is evidence
  of every capability that uses the term (`Cleap/Tests/CapabilityRecordChecked.lean`).
* **E3** (Astra, `doc/REVIEW-97-104.md` §1). The encoding's instance is evidence whole, arguments
  included: an instance builder applied to a law proved with `Classical.choice` makes the
  profile classical, though the builder and the pairing are constructive.
* **R4, one read.** The term and its evidence come from one read of the query: a read that fails
  refuses the registration with its cause, never an empty set of dependencies.
-/

namespace Cleap.Bridge.CapabilityRecordTests

open Lean Meta Cleap.Meta KicsLean Cleap.Bridge
open Cleap.Source (Obs Val)

/-! ## O1 -/

@[logic] def lamQ2 : Bit := let f : Bit → Bit := fun _ => (free : Bit); f Bit.zero

/-- A declaration that only has the name of a context. -/
def lamQ2.ctx : TypingCtx := fun _ => none

/-- A typing proof of the expected type (a fixture axiom). -/
axiom lamQ2.typed : ∀ n, TermTyping.Typed lamQ2.ctx (lamQ2.L n Supply.root)

/-- error: logic: `Cleap.Bridge.CapabilityRecordTests.lamQ2` has no generated typing context: the lifter declined to emit one (a logic variable inside a lambda), so `source` (answers over well-typed valuations, step N2) cannot be stated for it; the raw claim is `sourceRaw` -/
#guard_msgs in
@[logic_capability lamQ2 source]
theorem lamQ2_true : True := trivial

-- R4: the reader refuses `lamQ2`'s term, so no statement, and no profile, is issued for it.
/--
error: source%: unsupported type
  Bit → Bit
(only a type with two constants, a Peano-shaped type, and pairs of such types)
-/
#guard_msgs in
@[logic_capability lamQ2 sourceRaw]
theorem lamQ2_raw : True := trivial

/-! ## O2: a hand-written typing proof -/

set_option cleap.typing false in
/-- `e5` again: the first field of `(zero, failed)`. The generator types pair scrutinees since
step P1.3, so it is turned off here, leaving the typing to the hand. -/
@[logic] def e5o : Bit := match (Bit.zero, (failed : Bit)) with | (a, _) => a

theorem e5o_L (n : Nat) : e5o.L n = Bit.L.zero := by cases n <;> rfl

/-- The fixed statement, proved by hand (the generator is off). -/
theorem e5o.typed : ∀ n, TermTyping.Typed e5o.ctx (e5o.L n) := fun n => by
  rw [e5o_L]; exact Bit.L.TY.typed Bit.L.TY.zero

theorem e5o_noData : ∀ p s, e5o.ctx p ≠ some (.data s) := by noData_tac e5o.ctx e5o.ctxR

theorem e5o_sem (σ : Valuation) (n : Nat) :
    Semantics.sem σ (ofConst e5o.L n Supply.root) = .value .zero := by
  cases n <;> rfl

theorem e5o_raw (b : Bit) : Obs SourceTrees.e5m (enc b) ↔ answersRaw (ofConst e5o.L) b := by
  constructor
  · intro h
    have hb : b = .zero := enc_injective ((SourceTrees.e5m_obs _).mp h)
    subst hb
    exact ⟨0, σc .zero, σc_coherent _, e5o_sem _ 0⟩
  · rintro ⟨n, σ, _, hv⟩
    rw [e5o_sem] at hv
    cases hv
    exact (SourceTrees.e5m_obs _).mpr rfl

theorem x1_e5o : source% e5o = SourceTrees.e5m := rfl

@[logic_capability e5o source]
theorem e5o_source : SourceLevel e5o.ctx (source% e5o) Faithful.enc (ofConst e5o.L) :=
  SourceLevel.of_raw (KicsLean.answers_iff_raw_of_noData e5o_noData _) (x1_e5o ▸ e5o_raw)

/--
info: Cleap.Bridge.CapabilityRecordTests.e5o: program Cleap.Bridge.CapabilityRecordTests.e5o.L; typing context: generated (Cleap.Bridge.CapabilityRecordTests.e5o.ctx)
  relation proved: binding (source)
  classification (the reader's, of the query): binding
  source: Cleap.Bridge.CapabilityRecordTests.e5o_source; declaration: by hand; registration: by hand (an attribute); evidence: [Cleap.Bridge.CapabilityRecordTests.e5o_source, Cleap.Bridge.instFaithfulBitBit, Cleap.Bridge.CapabilityRecordTests.e5o.typed, KicsLean.answers_iff_raw_of_noData, Cleap.Bridge.CapabilityRecordTests.e5o_noData]; axioms: propext + Quot.sound
-/
#guard_msgs in #logic_record e5o

/-! ## Q3: an atom-free query means the same under both readings (step B1.4)

`e5o` posts no atom, so its registered binding statement gives the joint one. -/

theorem e5o_noAtom (n : Nat) : BranchTerm.NoAtom (ofConst e5o.L n Supply.root) := by
  show Bool.L.NoAtom (Bit.L.toRef (e5o.L n))
  rw [e5o_L]; constructor

theorem e5o_joint : SourceLevelA e5o.ctx (source% e5o) Faithful.enc (ofConst e5o.L) :=
  fun b => (e5o_source b).trans (answers_iff_answersA_of_noAtom e5o_noAtom b)

/-- info: 'Cleap.Bridge.CapabilityRecordTests.e5o_joint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms e5o_joint

/-! ## E1: a classical typing proof -/

set_option cleap.typing false in
@[logic] def e5c : Bit := match (Bit.zero, (failed : Bit)) with | (a, _) => a

theorem e5c_L (n : Nat) : e5c.L n = Bit.L.zero := by cases n <;> rfl

/-- The fixed statement, proved with `Classical.choice` on purpose. -/
theorem e5c.typed : ∀ n, TermTyping.Typed e5c.ctx (e5c.L n) := fun n => by
  have _ := Classical.choice (⟨0⟩ : Nonempty Nat)
  rw [e5c_L]; exact Bit.L.TY.typed Bit.L.TY.zero

theorem e5c_noData : ∀ p s, e5c.ctx p ≠ some (.data s) := by noData_tac e5c.ctx e5c.ctxR

theorem e5c_sem (σ : Valuation) (n : Nat) :
    Semantics.sem σ (ofConst e5c.L n Supply.root) = .value .zero := by
  cases n <;> rfl

theorem e5c_raw (b : Bit) : Obs SourceTrees.e5m (enc b) ↔ answersRaw (ofConst e5c.L) b := by
  constructor
  · intro h
    have hb : b = .zero := enc_injective ((SourceTrees.e5m_obs _).mp h)
    subst hb
    exact ⟨0, σc .zero, σc_coherent _, e5c_sem _ 0⟩
  · rintro ⟨n, σ, _, hv⟩
    rw [e5c_sem] at hv
    cases hv
    exact (SourceTrees.e5m_obs _).mpr rfl

theorem x1_e5c : source% e5c = SourceTrees.e5m := rfl

/-- The pairing itself needs no `Classical.choice`. -/
@[logic_capability e5c source]
theorem e5c_source : SourceLevel e5c.ctx (source% e5c) Faithful.enc (ofConst e5c.L) :=
  SourceLevel.of_raw (KicsLean.answers_iff_raw_of_noData e5c_noData _) (x1_e5c ▸ e5c_raw)

/-- info: Cleap.Bridge.CapabilityRecordTests.e5c_source: propext + Quot.sound -/
#guard_msgs in #axiom_profile e5c_source

-- The capability's profile is the union over its evidence: classical, through `e5c.typed`.
/--
info: Cleap.Bridge.CapabilityRecordTests.e5c: program Cleap.Bridge.CapabilityRecordTests.e5c.L; typing context: generated (Cleap.Bridge.CapabilityRecordTests.e5c.ctx)
  relation proved: binding (source)
  classification (the reader's, of the query): binding
  source: Cleap.Bridge.CapabilityRecordTests.e5c_source; declaration: by hand; registration: by hand (an attribute); evidence: [Cleap.Bridge.CapabilityRecordTests.e5c_source, Cleap.Bridge.instFaithfulBitBit, Cleap.Bridge.CapabilityRecordTests.e5c.typed, KicsLean.answers_iff_raw_of_noData, Cleap.Bridge.CapabilityRecordTests.e5c_noData]; axioms: propext + Quot.sound + Classical.choice
-/
#guard_msgs in #logic_record e5c

/-! ## E3: the whole encoding instance is evidence

`e5f` is `e5` once more. Its encoding is found through an instance builder, `mkFaithful`, whose
injectivity law comes from a helper class. The helper's instance, `chosenLaws`, is proved with
`Classical.choice`. The builder and the pairing (stated at S2's `enc` directly) are
constructive. The instances are local to this section, so nothing else sees them. -/

/-- A law of `Bit`'s encoding, as a helper class. -/
class BitLaws : Prop where
  inj : ∀ {x y : Bit}, enc x = enc y → x = y

/-- The helper, proved with `Classical.choice` on purpose. -/
theorem chosenLaws : BitLaws := by
  have _ := Classical.choice (⟨0⟩ : Nonempty Nat)
  exact ⟨enc_injective⟩

/-- A constructive builder: its encoding is `enc`, its injectivity the helper's. -/
@[instance_reducible] def mkFaithful [h : BitLaws] : Faithful Bit .bit where
  enc := enc
  injective := h.inj
  onto h := let ⟨b, hb⟩ := total_enc h; ⟨b, hb.symm⟩
  total b := by cases b <;> constructor
  ctors := (Bit.zero, Bit.one)
  preserves := ⟨rfl, rfl⟩

@[logic] def e5f : Bit := match (Bit.zero, (failed : Bit)) with | (a, _) => a

theorem e5f_L (n : Nat) : e5f.L n = Bit.L.zero := by cases n <;> rfl

-- `e5f.typed` is generated (step P1.3).

theorem e5f_noData : ∀ p s, e5f.ctx p ≠ some (.data s) := by noData_tac e5f.ctx e5f.ctxR

theorem e5f_sem (σ : Valuation) (n : Nat) :
    Semantics.sem σ (ofConst e5f.L n Supply.root) = .value .zero := by
  cases n <;> rfl

theorem e5f_raw (b : Bit) : Obs SourceTrees.e5m (enc b) ↔ answersRaw (ofConst e5f.L) b := by
  constructor
  · intro h
    have hb : b = .zero := enc_injective ((SourceTrees.e5m_obs _).mp h)
    subst hb
    exact ⟨0, σc .zero, σc_coherent _, e5f_sem _ 0⟩
  · rintro ⟨n, σ, _, hv⟩
    rw [e5f_sem] at hv
    cases hv
    exact (SourceTrees.e5m_obs _).mpr rfl

theorem x1_e5f : source% e5f = SourceTrees.e5m := rfl

/-- The pairing at `enc` itself: no helper in it. -/
theorem e5f_rawPairing : SourceLevelRaw (source% e5f) enc (ofConst e5f.L) := x1_e5f ▸ e5f_raw

theorem e5f_pairing : SourceLevel e5f.ctx (source% e5f) enc (ofConst e5f.L) :=
  SourceLevel.of_raw (KicsLean.answers_iff_raw_of_noData e5f_noData _) e5f_rawPairing

/-- info: Cleap.Bridge.CapabilityRecordTests.e5f_pairing: propext + Quot.sound -/
#guard_msgs in #axiom_profile e5f_pairing

section E3
attribute [local instance high] chosenLaws mkFaithful

@[logic_capability e5f source]
theorem e5f_source : SourceLevel e5f.ctx (source% e5f) enc (ofConst e5f.L) := e5f_pairing

@[logic_capability e5f sourceRaw]
theorem e5f_sourceRaw : SourceLevelRaw (source% e5f) enc (ofConst e5f.L) := e5f_rawPairing

end E3

-- The builder alone is constructive; the profile is classical through `chosenLaws`.
/--
info: Cleap.Bridge.CapabilityRecordTests.e5f: program Cleap.Bridge.CapabilityRecordTests.e5f.L; typing context: generated (Cleap.Bridge.CapabilityRecordTests.e5f.ctx)
  relation proved: binding (source), raw (sourceRaw)
  classification (the reader's, of the query): binding
  source: Cleap.Bridge.CapabilityRecordTests.e5f_source; declaration: by hand; registration: by hand (an attribute); evidence: [Cleap.Bridge.CapabilityRecordTests.e5f_source, Cleap.Bridge.CapabilityRecordTests.mkFaithful, Cleap.Bridge.CapabilityRecordTests.chosenLaws, Cleap.Bridge.CapabilityRecordTests.e5f.typed]; axioms: propext + Quot.sound + Classical.choice
  sourceRaw: Cleap.Bridge.CapabilityRecordTests.e5f_sourceRaw; declaration: by hand; registration: by hand (an attribute); evidence: [Cleap.Bridge.CapabilityRecordTests.e5f_sourceRaw, Cleap.Bridge.CapabilityRecordTests.mkFaithful, Cleap.Bridge.CapabilityRecordTests.chosenLaws]; axioms: propext + Quot.sound + Classical.choice
-/
#guard_msgs in #logic_record e5f

/-- info: Cleap.Bridge.CapabilityRecordTests.mkFaithful: propext + Quot.sound -/
#guard_msgs in #axiom_profile mkFaithful

end Cleap.Bridge.CapabilityRecordTests
