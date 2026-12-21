import Cleap.Bridge.PairSourceLemma
import Cleap.Bridge.PairResultRun
import Cleap.Source.PairObs
library_module bridge

/-!
# Cleap.Bridge.PairSource: a source theorem for a typed pair result (steps P7.1, P7.2, P7.4)

doc/TASK-P7.md G1–G3, G5, G7, C1, C2; decisions M1–M4, M7. Step P5's three pair-of-bits programs
(`Cleap.Bridge.PairResultRun`) are paired with their source terms by the fixed statement
`SourceLevel` over typed answers, at every fuel, every coherent, well-typed valuation and every
value (M2), with the generic pair encoding of `Cleap.Bridge.FaithfulProd` (M1):

* `twoFreeP`, `(free, free)`: the four pairs (`twoFree_source`);
* `sharedP`, `let x := free; (x, x)`: the diagonal (`shared_source`), and no off-diagonal pair at
  any fuel under any coherent, well-typed valuation (`shared_no_offDiag`, G3);
* `choiceTwiceP`, `let x := coin; (x, x)` (E1): the diagonal (`choiceTwice_source`).

Each is proved twice: directly (G2: the source's enumeration from `Cleap.Source.PairObs`, the joint
instance lemma, and a constructed valuation), and from statements about the fields with G5's
lemmas (`*_source'`). Soundness is the meaning of the program; completeness is a valuation built
from the observation (M3). No raw-answer and no search theorem is used.

Also the half-defined pair `(zero, failed)` (G7, M7) and the mutant of `sharedP` with two holes, which
pairs with no diagonal source (C2).
-/

namespace Cleap.Bridge.PairSource

open KicsLean
open Cleap.Source (Obs Val Ty Tm Total Derives)
open Cleap.Bridge.PairResultRun
open Cleap.Bridge.PairSourceLemma

/-! ## C1: step P5's encodings are G1's

Since step B7 (Y10) step P5's theorems use the registered encodings; these equalities stay as
migration tests. -/

/-- **C1.** P5's bit encoding is the registered encoding of `Bool`. -/
theorem enc_eq : PairResultRun.enc = (Faithful.enc : Bool → Val .bit) := by
  funext b; cases b <;> rfl

/-- **C1.** P5's pair encoding is G1's encoding of `Bool × Bool`. -/
theorem encP_eq : encP = (Faithful.enc : Bool × Bool → Val (.pair .bit .bit)) := by
  funext p; obtain ⟨b₁, b₂⟩ := p; cases b₁ <;> cases b₂ <;> rfl

/-! ## Facts about the constructed valuation -/

theorem hole_x (b₁ b₂ : Bool) : Instance (σof b₁ b₂) (KicsLean.Bool.L.hole x) b₁ := by
  unfold Instance; cases b₁ <;> cases b₂ <;> decide +kernel

theorem hole_y (b₁ b₂ : Bool) : Instance (σof b₁ b₂) (KicsLean.Bool.L.hole y) b₂ := by
  unfold Instance; cases b₁ <;> cases b₂ <;> decide +kernel

theorem coin_inst (b : Bool) : Instance (σof b b) PairResultRun.coin b := by
  unfold Instance; cases b <;> decide +kernel

/-- Every total bit is `enc` of a Boolean. -/
theorem obs_enc_bit {e : Tm [] .bit} (h : ∀ v : Val .bit, Total v → Derives .nil e v) (b : Bool) :
    Obs e (Faithful.enc b) :=
  ⟨Faithful.total b, h _ (Faithful.total b)⟩

/-! ## G2, directly -/

theorem twoFreeP_root (n : Nat) : twoFreeP n Supply.root = .mk (.hole x) (.hole y) := rfl
theorem sharedP_root (n : Nat) : sharedP n Supply.root = .mk (.hole x) (.hole x) := rfl
theorem choiceTwiceP_root (n : Nat) : choiceTwiceP n Supply.root = .mk PairResultRun.coin PairResultRun.coin := rfl

/-- **G2, `(free, free)`.** Every pair of bits is observed and is a typed answer. -/
theorem twoFree_source :
    SourceLevel Γ2 Cleap.Source.PairObs.twoFree Faithful.enc twoFreeP := by
  rintro ⟨u, v⟩
  rw [answers_mk_iff twoFreeP_root]
  constructor
  · intro _
    exact ⟨0, σof u v, (σof_ok u v).1, (σof_ok u v).2, hole_x u v, hole_y u v⟩
  · intro _
    rw [enc_pair, Cleap.Source.PairObs.twoFree_obs]
    cases u <;> cases v <;> simp [Faithful.enc, encBool]

/-- The source's diagonal, encoded. -/
theorem diag_enc_iff (u v : Bool) :
    ((Val.pair (Faithful.enc u) (Faithful.enc v) : Val (.pair .bit .bit)) = .pair .zero .zero ∨
      (Val.pair (Faithful.enc u) (Faithful.enc v) : Val (.pair .bit .bit)) = .pair .one .one) ↔
      u = v := by
  cases u <;> cases v <;> simp [Faithful.enc, encBool]

/-- **G2, `let x := free; (x, x)`.** The diagonal. -/
theorem shared_source :
    SourceLevel Γ2 Cleap.Source.PairObs.sharedFree Faithful.enc sharedP := by
  rintro ⟨u, v⟩
  rw [answers_mk_iff sharedP_root, enc_pair, Cleap.Source.PairObs.sharedFree_obs, diag_enc_iff]
  constructor
  · rintro rfl
    exact ⟨0, σof u u, (σof_ok u u).1, (σof_ok u u).2, hole_x u u, hole_x u u⟩
  · rintro ⟨_, _, _, _, h₁, h₂⟩
    have := h₁.symm.trans h₂
    cases this
    rfl

/-- **G3.** For `sharedP`, no off-diagonal pair is an answer: at no fuel, under no coherent,
well-typed valuation, is it the program's meaning. -/
theorem shared_no_offDiag (n : Nat) (σ : Valuation) (_ : Coherent σ)
    (_ : WellTypedValuation Γ2 σ) {u v : Bool} (huv : u ≠ v) :
    Semantics.sem σ (sharedP n Supply.root) ≠ .value (u, v) := by
  intro h
  obtain ⟨h₁, h₂⟩ := (Cleap.Std.ProdJoint.joint_instance σ _ _ u v).1 h
  have := h₁.symm.trans h₂
  cases this
  exact huv rfl

/-- **G3**, as a statement about typed answers. -/
theorem shared_not_answer {u v : Bool} (huv : u ≠ v) : ¬ answers Γ2 sharedP (u, v) :=
  fun ⟨n, σ, hc, hw, h⟩ => shared_no_offDiag n σ hc hw huv h

/-- **G2, one choice used twice** (E1, `let x := coin; (x, x)`). The diagonal. -/
theorem choiceTwice_source :
    SourceLevel Γ2 Cleap.Source.Examples.e1 Faithful.enc choiceTwiceP := by
  rintro ⟨u, v⟩
  rw [answers_mk_iff choiceTwiceP_root, enc_pair, Cleap.Source.Examples.e1_obs, diag_enc_iff]
  constructor
  · rintro rfl
    exact ⟨0, σof u u, (σof_ok u u).1, (σof_ok u u).2, coin_inst u, coin_inst u⟩
  · rintro ⟨n, σ, _, _, h₁, h₂⟩
    exact choiceTwice_sem_diag σ u v
      ((Cleap.Std.ProdJoint.joint_instance σ PairResultRun.coin PairResultRun.coin u v).2 ⟨h₁, h₂⟩)

/-! ## G7: the half-defined pair `(zero, failed)` (M7) -/

/-- `(zero, failed)`: a constant and a failure. -/
def zeroFailedP : Program BB := fun _ _ => .mk .false .fail

/-- **G7.** `(zero, failed)` has no typed answer: the failed field fails the pair. -/
theorem zeroFailed_no_answer (p : Bool × Bool) : ¬ answers Γ2 zeroFailedP p := by
  rintro ⟨n, σ, _, _, h⟩
  cases h

/-- **G7.** `(zero, failed)` pairs with its source: neither side has a total pair. (The first
projection observes `zero`, `PairObs.fstZeroFailed_obs`; that is a different specification, D41.) -/
theorem zeroFailed_source :
    SourceLevel Γ2 Cleap.Source.PairObs.zeroFailed Faithful.enc zeroFailedP :=
  fun p => ⟨fun h => absurd h (Cleap.Source.PairObs.zeroFailed_obs _),
    fun h => absurd h (zeroFailed_no_answer p)⟩

/-! ## C2: a mutant of `sharedP` with two holes -/

/-- `sharedP` with the second use of `x` replaced by a second hole `y`. -/
def sharedMutP : Program BB := fun _ _ => .mk (.hole x) (.hole y)

/-- **C2.** The mutant answers the off-diagonal pair `(false, true)`, which the diagonal source
does not observe. -/
theorem sharedMut_offDiag :
    answers Γ2 sharedMutP (false, true) ∧
      ¬ Obs Cleap.Source.PairObs.sharedFree (Faithful.enc (false, true)) := by
  refine ⟨⟨0, σof false true, (σof_ok _ _).1, (σof_ok _ _).2,
    (Cleap.Std.ProdJoint.joint_instance _ _ _ _ _).2 ⟨hole_x _ _, hole_y _ _⟩⟩, ?_⟩
  rw [enc_pair, Cleap.Source.PairObs.sharedFree_obs]
  simp [Faithful.enc, encBool]

/-- **C2.** So `SourceLevel` fails for the mutant against the diagonal source. -/
theorem sharedMut_not_source :
    ¬ SourceLevel Γ2 Cleap.Source.PairObs.sharedFree Faithful.enc sharedMutP :=
  fun h => sharedMut_offDiag.2 ((h (false, true)).mpr sharedMut_offDiag.1)

/-! ## G5 used: the three programs from their fields -/

/-- The field `free` read through root `x`. -/
theorem free_x_source :
    SourceLevel Γ2 (.free : Tm [] .bit) Faithful.enc (field fun _ => KicsLean.Bool.L.hole x) :=
  fun u => ⟨fun _ => ⟨0, σof u u, (σof_ok u u).1, (σof_ok u u).2, hole_x u u⟩,
    fun _ => obs_enc_bit (fun _ _ => Derives.free_iff.mpr trivial) u⟩

/-- The field `free` read through root `y`. -/
theorem free_y_source :
    SourceLevel Γ2 (.free : Tm [] .bit) Faithful.enc (field fun _ => KicsLean.Bool.L.hole y) :=
  fun u => ⟨fun _ => ⟨0, σof u u, (σof_ok u u).1, (σof_ok u u).2, hole_y u u⟩,
    fun _ => obs_enc_bit (fun _ _ => Derives.free_iff.mpr trivial) u⟩

/-- The field `coin` (`zero <|> one`) as the choice on `x`. -/
theorem coin_source : SourceLevel Γ2 (Tm.coin : Tm [] .bit) Faithful.enc (field fun _ => PairResultRun.coin) :=
  fun u => ⟨fun _ => ⟨0, σof u u, (σof_ok u u).1, (σof_ok u u).2, coin_inst u⟩,
    fun _ => obs_enc_bit (fun v hv => Derives.coin_iff.mpr (by
      rcases Total.bit_iff.mp hv with rfl | rfl
      · exact .inl (Cleap.Source.Le.refl _)
      · exact .inr (Cleap.Source.Le.refl _))) u⟩

/-- The two holes don't share: one valuation reads both chosen bits (`σof`). -/
theorem twoFree_glue : Glue (β₁ := Bool) (β₂ := Bool) Γ2 (fun _ => KicsLean.Bool.L.hole x)
    (fun _ => KicsLean.Bool.L.hole y) :=
  fun _ _ u _ _ v _ _ _ _ _ _ => ⟨0, σof u v, (σof_ok u v).1, (σof_ok u v).2, hole_x u v, hole_y u v⟩

/-- **G5 re-proves G2**, `(free, free)`: independent fields. -/
theorem twoFree_source' :
    SourceLevel Γ2 Cleap.Source.PairObs.twoFree Faithful.enc twoFreeP :=
  SourceLevel.pair_indep twoFreeP_root free_x_source free_y_source twoFree_glue

/-- **G5 re-proves G2**, `let x := free; (x, x)`: one value used twice. -/
theorem shared_source' :
    SourceLevel Γ2 Cleap.Source.PairObs.sharedFree Faithful.enc sharedP :=
  SourceLevel.pair_share sharedP_root free_x_source

/-- **G5 re-proves G2**, one choice used twice. -/
theorem choiceTwice_source' :
    SourceLevel Γ2 Cleap.Source.Examples.e1 Faithful.enc choiceTwiceP :=
  SourceLevel.pair_share choiceTwiceP_root coin_source

end Cleap.Bridge.PairSource

/-! ## Axioms (pinned; C4) -/

/-- info: 'Cleap.Bridge.PairSource.twoFree_source' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.PairSource.twoFree_source
/-- info: 'Cleap.Bridge.PairSource.shared_source' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.PairSource.shared_source
/-- info: 'Cleap.Bridge.PairSource.choiceTwice_source' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.PairSource.choiceTwice_source
/-- info: 'Cleap.Bridge.PairSource.twoFree_source'' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.PairSource.twoFree_source'
/-- info: 'Cleap.Bridge.PairSource.shared_source'' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.PairSource.shared_source'
/-- info: 'Cleap.Bridge.PairSource.choiceTwice_source'' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.PairSource.choiceTwice_source'
/-- info: 'Cleap.Bridge.PairSource.zeroFailed_source' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.PairSource.zeroFailed_source
