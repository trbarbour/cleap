import Cleap.Bridge.PairEnvAtomField
import Cleap.Bridge.PairRoute
import Cleap.Bridge.PairSound

/-!
# Cleap.Bridge.PeanoBridge: the number owner's bridge part (step E11.2)

doc/TASK-E11.md D2; doc/DESIGN.md D42. The lifted numbers `Cleap.Std.N.L` have one owner,
`Cleap.Std.Peano` (`Cleap.Meta.liftOwners`, step E11.1). The owner's runtime modules cannot import the
proof side, so its instances of **bridge classes** (classes declared in reusable-bridge modules) live in
this one designated module, the owner's listed bridge part (`LiftOwner.bridgeModules`):

* `instHoleScalarN : HoleScalar N.L N .nat`: a number hole realises every value; its ground term is the
  numeral `KicsLean.num` of the value (until step E11 in `Cleap.Bridge.PairEnvKit`);
* `instAtomFieldN : AtomField N.L N`: the runtime's reading of that ground term is the source numeral of
  the value's encoding (until step E11 in `Cleap.Bridge.PairEnvAtom`);
* `Cleap.Bridge.PairEnvKit.const_n_zero`: the constant rule for Peano `zero`, which uses the hole
  reading (until step E11 in `Cleap.Bridge.PairEnvKit`; name kept).

This module imports the classes' modules; they never import it. The owner scan accepts a bridge-class
instance on `N.L` only from here; any other exported one, in either import order, is refused
(`Cleap/Tests/E11RogueNumber.lean`, `Cleap/Tests/E11ClientAB.lean`, `Cleap/Tests/E11ClientBA.lean`).
-/

namespace Cleap.Bridge.PeanoBridge

open KicsLean
open Cleap.Bridge.PairEnvKit
open Cleap.Bridge.PairEnvAtom (AtomField)
open Cleap.Std (N)
open KicsLean.Tests.Milestone (num)

instance instHoleScalarN : HoleScalar Cleap.Std.N.L N .nat where
  code := .nat
  hole := Cleap.Std.N.L.hole
  gr u := num (Cleap.Std.N.L.toVal u)
  gr_matches _ := num_matchesTypeCode _
  sem_hole σ₁ σ₂ i h := by
    show Sem.map Cleap.Std.N.L.ofVal (Sem.ofOption (N.L.decode (σ₁ i))) =
      Sem.map Cleap.Std.N.L.ofVal (Sem.ofOption (N.L.decode (σ₂ i)))
    rw [h]
  inst_hole σ i u h := by
    show Sem.map Cleap.Std.N.L.ofVal (Sem.ofOption (N.L.decode (σ i))) = _
    rw [h, KicsLean.N.L.decode_num]
    show Sem.value (Cleap.Std.N.L.ofVal (Cleap.Std.N.L.toVal u)) = _
    rw [Cleap.Std.N.L.ofVal_toVal]
  top w := peN (PairComplete.totN w)
  le_top := le_encN
  gr_onto g h := by
    obtain ⟨k, rfl⟩ := num_onto g h
    exact ⟨Cleap.Std.N.L.ofVal k, by rw [Cleap.Std.N.L.toVal_ofVal]⟩
  decode_gr u := by
    show (KicsLean.N.L.decode (num (Cleap.Std.N.L.toVal u))).map Cleap.Std.N.L.ofVal = some u
    rw [KicsLean.N.L.decode_num, Option.map_some, Cleap.Std.N.L.ofVal_toVal]

instance instAtomFieldN : AtomField Cleap.Std.N.L N where
  read_gr u := by
    show KicsLean.N.L.decode (KicsLean.Tests.Milestone.num (Cleap.Std.N.L.toVal u)) = _
    rw [KicsLean.N.L.decode_num]
    conv => rhs; rw [← Cleap.Std.N.L.ofVal_toVal u]
    rw [PairRoute.enc_ofVal, PairSound.num?_ofNat]

end Cleap.Bridge.PeanoBridge

namespace Cleap.Bridge.PairEnvKit

open KicsLean
open Cleap.Source (Derives)
open Cleap.Std (N)

/-! The constant rule for Peano `zero` needs the number's hole reading, so it moved here with the
instance (step E11.2); it keeps its name, which the pair emitter writes. -/

/-- Peano `zero`. -/
theorem const_n_zero : Const (α := Cleap.Std.N.L) (fun {_} => .nzero) Cleap.Std.N.L.zero
    Cleap.Std.N.zero 0 where
  src _ _ := Derives.nzero_iff
  sem _ := rfl
  holds σ i := by
    constructor
    · intro h
      apply HoleScalar.inst_hole
      revert h
      show (σ i).ctorIs 0 0 = true → _
      cases σ i with
      | app k args =>
        intro h
        simp only [GTerm.ctorIs, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, hl⟩ := h
        have e : args = [] := List.length_eq_zero_iff.mp hl
        subst e; rfl
    · intro h
      show (σ i).ctorIs 0 0 = true
      have h' : Sem.map Cleap.Std.N.L.ofVal (Sem.ofOption (N.L.decode (σ i))) =
          .value Cleap.Std.N.zero := h
      revert h'
      cases σ i with
      | app k args =>
        match k, args with
        | 0, [] => intro _; rfl
        | 1, [g] =>
          show Sem.map Cleap.Std.N.L.ofVal (Sem.ofOption ((N.L.decode g).map (· + 1))) = _ → _
          cases N.L.decode g with
          | none => intro h; cases h
          | some m => intro h; cases h
        | 0, _ :: _ => intro h; cases h
        | 1, [] => intro h; cases h
        | 1, _ :: _ :: _ => intro h; cases h
        | _ + 2, _ => intro h; cases h

end Cleap.Bridge.PairEnvKit

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Bridge.PairEnvKit.const_n_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Bridge.PairEnvKit.const_n_zero
