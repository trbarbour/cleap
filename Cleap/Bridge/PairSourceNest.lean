import Cleap.Bridge.OpenPaired
import Cleap.Bridge.PairSourceLemma
import Cleap.Meta.Audit

/-!
# Cleap.Bridge.PairSourceNest: a number and a pair of numbers (step P7.4, G6)

doc/TASK-P7.md G6. The generic pair encoding composes: `N × (N × N)` is encoded as
`pair nat (pair nat nat)` by instance resolution alone, the inner pair by the same generic
instance (`nest_instance`, `enc_nest`). And one program's `SourceLevel`: the generated query
`nestQ`, `let x := free; let y := free; (x, (x, y))`, whose typed answers are the triples
`(u, (u, w))` over all numbers, the same `x` in the outer field and in the inner pair's first.
-/

namespace Cleap.Bridge.PairSourceNest

open KicsLean
open Cleap.Tests (N)
open Cleap.Source (Obs Val Ty Tm Total Derives)
open Cleap.Bridge.PairSourceLemma
open KicsLean.Tests.Milestone (num)

/-- **G6.** A number and a pair of numbers, sharing `x`. -/
@[logic] def nestQ : N × (N × N) :=
  let x : N := free
  let y : N := free
  (x, (x, y))

/-! ## G1 composes -/

/-- **G6.** The encoding of `N × (N × N)` is the generic pair instance, twice. -/
theorem nest_instance :
    (inferInstance : Faithful (N × (N × N)) (.pair .nat (.pair .nat .nat))) =
      @instFaithfulProd N (N × N) .nat (.pair .nat .nat) _ instFaithfulProd := rfl

/-- **G6.** Law 4 for the nested pair, from `enc_pair` twice. -/
theorem enc_nest (u v w : N) :
    (Faithful.enc (u, (v, w)) : Val (.pair .nat (.pair .nat .nat))) =
      .pair (encN u) (.pair (encN v) (encN w)) := rfl

/-! ## The program -/

theorem x1_nestQ : source% nestQ =
    (.let_ .free (.let_ .free (.pair (.var (.there .here))
      (.pair (.var (.there .here)) (.var .here)))) : Tm [] (.pair .nat (.pair .nat .nat))) := rfl

/-- The two holes. -/
abbrev hx : Cleap.Tests.N.L := Cleap.Tests.N.L.hole (.prog [0])
abbrev hy : Cleap.Tests.N.L := Cleap.Tests.N.L.hole (.prog [1])

theorem nestQ_root (n : Nat) : nestQ.L n Supply.root = .mk hx (.mk hx hy) := rfl

/-- The valuation giving root `[0]` the number `u` and root `[1]` the number `w`. -/
def σof (u w : N) : Valuation :=
  Valuation.ofRoots fun q => if q = [0] then num (N.L.toVal u) else num (N.L.toVal w)

theorem σof_ok (u w : N) : Coherent (σof u w) ∧ WellTypedValuation nestQ.ctx (σof u w) := by
  refine ⟨Valuation.ofRoots_coherent _, wellTyped_ofRootsT ?_⟩
  intro q s h
  simp only [nestQ.ctx, nestQ.ctxR] at h
  split at h
  · cases h
  · split at h
    · cases h
      split <;> exact Cleap.Tests.OpenAnswer.num_matchesTypeCode _
    · cases h
      split <;> exact Cleap.Tests.OpenAnswer.num_matchesTypeCode _
    · cases h

theorem hole_inst (σ : Valuation) (i : ID) (k : N) (h : σ i = num (N.L.toVal k)) :
    Instance σ (Cleap.Tests.N.L.hole i) k := by
  unfold Instance
  rw [Cleap.Tests.OpenAnswer.sem_eq]
  show (Sem.ofOption (KicsLean.N.L.decode (σ i))).map N.L.ofVal = _
  rw [h, KicsLean.N.L.decode_num]
  show Sem.value (N.L.ofVal (N.L.toVal k)) = _
  rw [N.L.ofVal_toVal]

theorem hx_inst (u w : N) : Instance (σof u w) hx u :=
  hole_inst _ _ _ rfl

theorem hy_inst (u w : N) : Instance (σof u w) hy w :=
  hole_inst _ _ _ rfl

/-! ## The source side -/

theorem obs_nest {u v w : Val .nat} :
    Obs (source% nestQ) (.pair u (.pair v w)) ↔ u = v ∧ Total u ∧ Total w := by
  rw [x1_nestQ]
  constructor
  · rintro ⟨ht, h⟩
    obtain ⟨tu, tvw⟩ := Total.pair_iff.mp ht
    obtain ⟨tv, tw⟩ := Total.pair_iff.mp tvw
    obtain ⟨a, _, h₁⟩ := Derives.let_iff.mp h
    obtain ⟨b, _, h₂⟩ := Derives.let_iff.mp h₁
    obtain ⟨d₁, d₂⟩ := Derives.pair_pair_iff.mp h₂
    obtain ⟨d₃, _⟩ := Derives.pair_pair_iff.mp d₂
    have e₁ : u = a := tu.le_eq (Derives.var_iff.mp d₁)
    have e₂ : v = a := tv.le_eq (Derives.var_iff.mp d₃)
    exact ⟨e₁.trans e₂.symm, tu, tw⟩
  · rintro ⟨rfl, tu, tw⟩
    exact ⟨.pair tu (.pair tu tw), Derives.let_iff.mpr ⟨u, .free, Derives.let_iff.mpr ⟨w, .free,
      Derives.pair_pair_iff.mpr ⟨.var (Cleap.Source.Le.refl _), Derives.pair_pair_iff.mpr
        ⟨.var (Cleap.Source.Le.refl _), .var (Cleap.Source.Le.refl _)⟩⟩⟩⟩⟩

/-! ## G6 -/

/-- **G6.** `nestQ` observes exactly its typed answers, with the composed encoding. -/
theorem nestQ_source : SourceLevel nestQ.ctx (source% nestQ) Faithful.enc nestQ.L := by
  refine SourceLevel.pair_of_joint nestQ_root fun u vw => ?_
  obtain ⟨v, w⟩ := vw
  rw [enc_pair, obs_nest]
  constructor
  · rintro ⟨he, _, _⟩
    have huv : u = v := Faithful.injective he
    subst huv
    exact ⟨0, σof u w, (σof_ok u w).1, (σof_ok u w).2, hx_inst u w,
      (Cleap.Std.ProdJoint.joint_instance _ _ _ _ _).2 ⟨hx_inst u w, hy_inst u w⟩⟩
  · rintro ⟨n, σ, _, _, h₁, h₂⟩
    obtain ⟨h₃, _⟩ := (Cleap.Std.ProdJoint.joint_instance σ hx hy v w).1 h₂
    have huv : u = v := by
      have := h₁.symm.trans h₃
      cases this
      rfl
    subst huv
    exact ⟨rfl, Faithful.total u, Faithful.total w⟩

end Cleap.Bridge.PairSourceNest

/-! ## Axioms (pinned; C4) -/

/-- info: 'Cleap.Bridge.PairSourceNest.nestQ_source' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.PairSourceNest.nestQ_source

/-! The generated code of this module's environment passes the generated-code audit (D29):
every generated declaration in this module's environment, `nestQ`'s included. Pinned here, not in
`Axioms.lean` or `AxiomsOpen.lean`, so those pins don't move. -/
/-- info: audit: 188 generated declarations, structural, axiom-free up to tier 2 callees, profiles: 187 none, 1 propext + Quot.sound; 527 generated proofs, structural, executable, profiles: 170 none, 357 propext + Quot.sound -/
#guard_msgs in
#audit_generated
