import Cleap.Bridge.Capability
import Cleap.Bridge.PairSourceLemma
import Cleap.Meta.AuditChecks

/-!
# Cleap.Bridge.PairSourceGen: `SourceLevel` for a generated pair query (step P7.3, G4, C3)

doc/TASK-P7.md M5, M6, G4, C3. One `@[logic]` declaration with a pair result, two free bits
`twoFreeQ`. Its generated lift `twoFreeQ.L`, generated context `twoFreeQ.ctx` and generated typing
evidence `twoFreeQ.typed` exist (the owner's instances for `Prod.L`, step P5). The theorem `G4`
is the fixed statement of `source` for it: the term `source% twoFreeQ` (the reader's
`let x := free; let y := free; (x, y)`), the generic pair encoding of `Bit × Bit` (G1), typed
answers. Proved by hand, against typed answers (M3).

**Registration (M6)** is done (`twoFreeQ_source_reg`, pinned below). Step P7 found it refused at
the encoding: `checkFaithfulCtors` read the listed pair of field reads as a constructor list and
compared it with `Prod`'s one declared constructor (`doc/reports/REPORT-P7.md` F5). Step B6 added
the pair case of the constructor check, and the registration is accepted since (status note
corrected in step E3, H9). The typing source's report is pinned as it is today (C3); since step
B7 (Y9, O10) it says that typed source correspondence is available directly and that the
conversion from raw answers lacks conservation.
-/

namespace Cleap.Bridge.PairSourceGen

open KicsLean
open Cleap.Source (Obs Val Ty Tm Total Derives)
open Cleap.Bridge.PairSourceLemma

/-- **M5.** Two free bits, as a pair result. -/
@[logic] def twoFreeQ : Bit × Bit :=
  let x : Bit := free
  let y : Bit := free
  (x, y)

/-- The reader's term (X1). -/
theorem x1_twoFreeQ : source% twoFreeQ =
    (.let_ .free (.let_ .free (.pair (.var (.there .here)) (.var .here))) :
      Tm [] (.pair .bit .bit)) := rfl

/-- The generated lift at the root: two holes on the roots `[0]` and `[1]`. -/
theorem twoFreeQ_root (n : Nat) :
    twoFreeQ.L n Supply.root = .mk (Bit.L.hole (.prog [0])) (Bit.L.hole (.prog [1])) := rfl

/-! ## The source side -/

/-- `let x := free; let y := free; (x, y)` observes every total pair. -/
theorem obs_twoFreeQ {a b : Ty} {u : Val a} {v : Val b} :
    Obs (.let_ .free (.let_ .free (.pair (.var (.there .here)) (.var .here))) :
      Tm [] (.pair a b)) (.pair u v) ↔ Total u ∧ Total v := by
  constructor
  · rintro ⟨ht, _⟩
    exact Total.pair_iff.mp ht
  · rintro ⟨hu, hv⟩
    exact ⟨.pair hu hv, Derives.let_iff.mpr ⟨u, .free, Derives.let_iff.mpr ⟨v, .free,
      Derives.pair_pair_iff.mpr ⟨.var (Cleap.Source.Le.refl _), .var (Cleap.Source.Le.refl _)⟩⟩⟩⟩

/-! ## The constructed valuation -/

/-- A ground `Bit`. -/
def gBit : Bit → GTerm
  | .zero => .app 0 []
  | .one => .app 1 []

/-- The valuation giving root `[0]` the bit `b₁` and root `[1]` the bit `b₂`. -/
def σof (b₁ b₂ : Bit) : Valuation :=
  Valuation.ofRoots fun q => if q = [0] then gBit b₁ else gBit b₂

theorem σof_ok (b₁ b₂ : Bit) :
    Coherent (σof b₁ b₂) ∧ WellTypedValuation twoFreeQ.ctx (σof b₁ b₂) := by
  refine ⟨Valuation.ofRoots_coherent _, wellTyped_ofRootsT ?_⟩
  intro q s h
  simp only [twoFreeQ.ctx, twoFreeQ.ctxR] at h
  split at h
  · cases h
  · split at h
    · cases h
      have : q = [0] := by
        have := congrArg List.reverse ‹List.reverse q = [0]›; simpa using this
      subst this; cases b₁ <;> rfl
    · cases h
      have : q = [1] := by
        have := congrArg List.reverse ‹List.reverse q = [1]›; simpa using this
      subst this; cases b₂ <;> rfl
    · cases h

theorem hole0 (b₁ b₂ : Bit) : Instance (σof b₁ b₂) (Bit.L.hole (.prog [0])) b₁ := by
  unfold Instance; cases b₁ <;> cases b₂ <;> decide +kernel

theorem hole1 (b₁ b₂ : Bit) : Instance (σof b₁ b₂) (Bit.L.hole (.prog [1])) b₂ := by
  unfold Instance; cases b₁ <;> cases b₂ <;> decide +kernel

/-! ## G4 -/

/-- **G4.** The generated pair query observes exactly its typed answers, with the generic pair
encoding: `SourceLevel twoFreeQ.ctx (source% twoFreeQ) Faithful.enc twoFreeQ.L`. -/
theorem twoFreeQ_source : SourceLevel twoFreeQ.ctx (source% twoFreeQ) Faithful.enc twoFreeQ.L := by
  rw [x1_twoFreeQ]
  refine SourceLevel.pair_of_joint twoFreeQ_root fun u v => ?_
  rw [obs_twoFreeQ]
  exact ⟨fun _ => ⟨0, σof u v, (σof_ok u v).1, (σof_ok u v).2, hole0 u v, hole1 u v⟩,
    fun _ => ⟨Faithful.total u, Faithful.total v⟩⟩

/-! ## C3 and M6: what the generator and registration say

Registration of `source` for the pair result is accepted since step B6, which added the pair case
of the constructor check (F5 of `doc/reports/REPORT-P7.md`): the field reads are the fields'
registered encodings after the projections. No conservation theorem is asked for. -/

/--
info: twoFreeQ: typed: twoFreeQ.typed; not conserving: pair result: typed source correspondence is available directly (`SourceLevel` against typed answers); the conversion from raw answers lacks conservation (no `Conserves` instance for a pair)
-/
#guard_msgs in #logic_typing twoFreeQ

@[logic_capability twoFreeQ source]
theorem twoFreeQ_source_reg : SourceLevel twoFreeQ.ctx (source% twoFreeQ) Faithful.enc twoFreeQ.L :=
  twoFreeQ_source

/--
info: Cleap.Bridge.PairSourceGen.twoFreeQ: program Cleap.Bridge.PairSourceGen.twoFreeQ.L; typing context: generated (Cleap.Bridge.PairSourceGen.twoFreeQ.ctx)
  relation proved: binding (source)
  classification (the reader's, of the query): binding
  source: Cleap.Bridge.PairSourceGen.twoFreeQ_source_reg; declaration: by hand; registration: by hand (an attribute); evidence: [Cleap.Bridge.PairSourceGen.twoFreeQ_source_reg, Cleap.Bridge.instFaithfulProd, Cleap.Bridge.Bit, Cleap.Source.Ty.bit, Cleap.Bridge.instFaithfulBitBit, Cleap.Bridge.PairSourceGen.twoFreeQ.typed]; axioms: propext + Quot.sound
-/
#guard_msgs in #logic_record twoFreeQ

end Cleap.Bridge.PairSourceGen

/-! ## Axioms (pinned; C4) -/

/-- info: 'Cleap.Bridge.PairSourceGen.twoFreeQ_source' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.PairSourceGen.twoFreeQ_source

/-! The generated code of this module's environment passes the generated-code audit (D29):
every generated declaration in this module's environment, `twoFreeQ`'s included. Pinned here, not in
`Axioms.lean` or `AxiomsOpen.lean`, so those pins don't move. -/
/--
info: audit: 125 generated declarations, structural, axiom-free up to tier 2 callees, profiles: 125 none; 699 generated proofs, structural, executable, profiles: 253 none, 446 propext + Quot.sound
-/
#guard_msgs in
#audit_generated

/-! ## C3: `#logic_encoding` for the result type

The pair encoding is found (`instFaithfulProd`) and passes the pair case of the constructor check
(step B6; F5 of `doc/reports/REPORT-P7.md`). The fields' encodings are unchanged (C5). -/

/--
info: Cleap.Bridge.Bit ×
  Cleap.Bridge.Bit: faithful encoding Cleap.Bridge.instFaithfulProd as Cleap.Source.Ty.bit.pair
  Cleap.Source.Ty.bit; field reads: the fields' registered encodings after `Prod.fst` and `Prod.snd`, read by the reader as the source pair
-/
#guard_msgs in #logic_encoding Cleap.Bridge.Bit × Cleap.Bridge.Bit

/--
info: Cleap.Bridge.Bit: faithful encoding Cleap.Bridge.instFaithfulBitBit as Cleap.Source.Ty.bit; constructors Cleap.Bridge.Bit.zero, Cleap.Bridge.Bit.one read by the reader as the source constructors
-/
#guard_msgs in #logic_encoding Cleap.Bridge.Bit

/--
info: Bool: faithful encoding Cleap.Bridge.instFaithfulBool as Cleap.Source.Ty.bit; constructors Bool.false, Bool.true read by the reader as the source constructors
-/
#guard_msgs in #logic_encoding Bool
