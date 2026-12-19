import Cleap.Bridge.PairEnvKit
import Cleap.Bridge.PairEnvJoint
import Cleap.Bridge.PairRoute

/-!
# Cleap.Bridge.PairEnvAtom: an atom guard on a projection of a free pair, as a reader (step V11.2)

doc/TASK-V11.md J2, J3, K2; Fable's ruling 1 on V11 (items 3, 4). The guard of the milestone
query, `atom!(1 ≤ p.1) &> …`, is read as `let x := p.1; atom le [(-1, x)] 1` (P11's ruling 2b),
and posted by the lift as the atom `⟨[(.arg 0 (.prog q), -1)], 1, .le⟩` on the first field's ID of
the pair hole on the root `q`. Its truth is the atom's truth at the valuation (the joint meaning).

**J3: key and truth apart.** Which ID the lift allocated for the guard (`.prog k` in
`guard (.prog k) (.atom a) T`) is a proved equation about the lifted program, emitted per query
(`q.guard_shape`, by `cases n <;> rfl`). Which locations decide the truth is `truth_congr`: the
atom's truth depends only on the IDs of its terms. Neither is derived from the other.

**The reader pair** (`GSA`, `GCA` below): where `x` is realised by the pair hole on `q`, and `q` is a
root of type `nat × nat`, the source guard derives success in the realisation **exactly** when the
atom is true at the valuation. Stated for one term with any coefficient, constant and relation, on
either field (`Proj.fst`, `Proj.snd`): that covers the milestone query and its mutants; an atom of
two or more terms is refused by the emitter. One lemma per owner and projection, not per atom shape.

**Projections in the result** (T3): `FS.proj` / `FC.proj`, a projection of the pair variable
against the field hole `.arg k (.prog q)`.
-/

namespace Cleap.Bridge.PairEnvAtom

open KicsLean
open Cleap.Source (Obs Val Ty Tm Total Derives Env Ctx Var Rel linVal)
open Cleap.Bridge.PairFrame
open Cleap.Bridge.PairEnv
open Cleap.Bridge.PairEnvKit
open Cleap.Tests (N)

/-! ## The truth of an atom depends only on its terms' IDs (J3, the second lemma) -/

theorem sumRead_congr {r₁ r₂ : ID → Option Nat} :
    ∀ (ts : List (ID × Int)), (∀ i ∈ ts.map Prod.fst, r₁ i = r₂ i) →
      LinAtom.sumRead r₁ ts = LinAtom.sumRead r₂ ts
  | [], _ => rfl
  | (x, c) :: ts, h => by
    have hx : r₁ x = r₂ x := h x (List.mem_cons_self ..)
    have ht := sumRead_congr ts (fun i hi => h i (List.mem_cons_of_mem _ hi))
    simp only [LinAtom.sumRead, hx, ht]

/-- **`truth_congr`**: two valuations that agree on an atom's IDs give it the same truth. -/
theorem truth_congr (a : LinAtom) {σ₁ σ₂ : Valuation}
    (h : ∀ i ∈ a.terms.map Prod.fst, σ₁ i = σ₂ i) : a.truth σ₁ = a.truth σ₂ := by
  unfold LinAtom.truth LinAtom.truthR
  rw [sumRead_congr a.terms (fun i hi => by rw [h i hi])]

/-! ## The source atom and the posted atom -/

/-- The posted relation of a source relation. -/
def relOf : Rel → LinRel
  | .le => .le
  | .eq => .eq

theorem relHolds_relOf (r : Rel) (s : Int) : LinAtom.relHolds (relOf r) s = r.test s := by
  cases r <;> rfl

/-- Which field of a pair. -/
inductive Proj where
  | fst
  | snd
  deriving DecidableEq, Repr

/-- The field index (`.arg k`) of a projection. -/
def Proj.idx : Proj → Nat
  | .fst => 0
  | .snd => 1

/-- The source projection. -/
def Proj.tm {Γ : Ctx} {a : Ty} : Proj → Tm Γ (.pair a a) → Tm Γ a
  | .fst, e => .fst e
  | .snd, e => .snd e

/-- The single-term atom on field `k` of the pair on root `q`, as the lift posts it. -/
def postedAtom (q : List Nat) (k : Proj) (c d : Int) (r : Rel) : LinAtom :=
  ⟨[(.arg k.idx (.prog q), c)], d, relOf r⟩

/-- The source guard: `let x := p.k; atom r [(c, x)] d`. -/
def srcGuard {Γ : Ctx} (x : Var Γ (.pair .nat .nat)) (k : Proj) (c d : Int) (r : Rel) :
    Tm Γ .bit :=
  .let_ (k.tm (.var x)) (.atom r [(c, .here)] d)

theorem posted_truth (σ : Valuation) (q : List Nat) (k : Proj) (c d : Int) (r : Rel) :
    (postedAtom q k c d r).truth σ = true ↔
      ∃ m, KicsLean.N.L.decode (σ (.arg k.idx (.prog q))) = some m ∧ r.test (c * m + d) = true := by
  simp only [LinAtom.truth, LinAtom.truthR, postedAtom, LinAtom.sumRead]
  cases hd : KicsLean.N.L.decode (σ (.arg k.idx (.prog q))) with
  | none => simp
  | some m => simp [relHolds_relOf]

/-! ## A pair root of numbers under an OK valuation -/

variable {S : TypingCtx}

theorem decode_num' : ∀ m, KicsLean.N.L.decode (KicsLean.Tests.Milestone.num m) = some m :=
  KicsLean.N.L.decode_num

/-- Under an OK valuation, a root of type `nat × nat` holds two numerals, the fields' IDs hold them,
and the realisation of the pair hole is the pair of their numerals. -/
theorem pair_root {σ : Valuation} (hσ : OK S σ) {q : List Nat}
    (hq : S q = some (.data (.prod .nat .nat))) :
    ∃ m₁ m₂, σ (.arg 0 (.prog q)) = KicsLean.Tests.Milestone.num m₁ ∧
      σ (.arg 1 (.prog q)) = KicsLean.Tests.Milestone.num m₂ ∧
      valOf (a := .pair .nat .nat) σ (Prod.L.hole (.prog q) : Prod.L Cleap.Tests.N.L Cleap.Tests.N.L) =
        .pair (Val.ofNat m₁) (Val.ofNat m₂) := by
  have ht : matchesTypeCode (.prod .nat .nat) (σ (.prog q)) = true :=
    hσ.2 (.prog q) _ (by simp only [typeCodeOf, hq])
  obtain ⟨g₁, g₂, hs, h₁, h₂⟩ := Cleap.Std.ProdProjSem.prod_shape ht
  obtain ⟨e₀, e₁⟩ := Cleap.Std.ProdProjSem.children_eq hσ.1 hs
  obtain ⟨m₁, rfl⟩ := num_onto g₁ h₁
  obtain ⟨m₂, rfl⟩ := num_onto g₂ h₂
  refine ⟨m₁, m₂, e₀, e₁, ?_⟩
  have hg : σ (.prog q) = HoleScalar.gr (α := Prod.L Cleap.Tests.N.L Cleap.Tests.N.L)
      (Cleap.Tests.N.L.ofVal m₁, Cleap.Tests.N.L.ofVal m₂) := by
    rw [hs]
    show _ = GTerm.app 0 [KicsLean.Tests.Milestone.num (Cleap.Tests.N.L.toVal (Cleap.Tests.N.L.ofVal m₁)),
      KicsLean.Tests.Milestone.num (Cleap.Tests.N.L.toVal (Cleap.Tests.N.L.ofVal m₂))]
    rw [Cleap.Tests.N.L.toVal_ofVal, Cleap.Tests.N.L.toVal_ofVal]
  have hv := valOf_hole (α := Prod.L Cleap.Tests.N.L Cleap.Tests.N.L) (a := .pair .nat .nat) hg
  refine hv.trans ?_
  rw [enc_pair, PairRoute.enc_ofVal, PairRoute.enc_ofVal]

/-- The projected field of the realisation. -/
theorem proj_derives_iff {Γ : Ctx} {ρ : Env Γ} {x : Var Γ (.pair .nat .nat)} {m₁ m₂ : Nat}
    (hx : ρ.get x = .pair (Val.ofNat m₁) (Val.ofNat m₂)) (k : Proj) (w : Val .nat) :
    Derives ρ (k.tm (.var x)) w ↔ w ⊑ (match k with | .fst => Val.ofNat m₁ | .snd => Val.ofNat m₂) := by
  cases k with
  | fst =>
    show Derives ρ (.fst (.var x)) w ↔ _
    rw [Derives.fst_iff, Derives.var_iff, hx]
    constructor
    · rintro (rfl | h)
      · exact .bot
      · cases h with | pair h₁ _ => exact h₁
    · intro h; exact .inr (.pair h .bot)
  | snd =>
    show Derives ρ (.snd (.var x)) w ↔ _
    rw [Derives.snd_iff, Derives.var_iff, hx]
    constructor
    · rintro (rfl | h)
      · exact .bot
      · cases h with | pair _ h₂ => exact h₂
    · intro h; exact .inr (.pair .bot h)

/-! ## The guard reader (K2) -/

section Reader

variable {Γ : Ctx} {E : Valuation → Env Γ} {x : Var Γ (.pair .nat .nat)} {q : List Nat}

/-- The field's numeral, by projection. -/
def pick (k : Proj) (m₁ m₂ : Nat) : Nat := match k with | .fst => m₁ | .snd => m₂

theorem pick_val (k : Proj) (m₁ m₂ : Nat) :
    (match k with | .fst => Val.ofNat m₁ | .snd => Val.ofNat m₂) = Val.ofNat (pick k m₁ m₂) := by
  cases k <;> rfl

theorem pick_id (k : Proj) {σ : Valuation} {m₁ m₂ : Nat}
    (e₀ : σ (.arg 0 (.prog q)) = KicsLean.Tests.Milestone.num m₁)
    (e₁ : σ (.arg 1 (.prog q)) = KicsLean.Tests.Milestone.num m₂) :
    σ (.arg k.idx (.prog q)) = KicsLean.Tests.Milestone.num (pick k m₁ m₂) := by
  cases k
  · exact e₀
  · exact e₁

/-- **Guard soundness** (`sG` of `env_core`): where the posted atom is true, the source guard
derives success in the realisation. -/
theorem GSA {σ : Valuation} (hσ : OK S σ) (hq : S q = some (.data (.prod .nat .nat)))
    (he : (E σ).get x = valOf (a := .pair .nat .nat) σ
      (Prod.L.hole (.prog q) : Prod.L Cleap.Tests.N.L Cleap.Tests.N.L))
    (k : Proj) (c d : Int) (r : Rel) (ht : (postedAtom q k c d r).truth σ = true) :
    Derives (E σ) (srcGuard x k c d r) .one := by
  obtain ⟨m₁, m₂, e₀, e₁, hv⟩ := pair_root hσ hq
  rw [hv] at he
  obtain ⟨m, hm, hr⟩ := (posted_truth σ q k c d r).mp ht
  rw [pick_id k e₀ e₁, decode_num'] at hm
  cases hm
  refine Derives.let_iff.mpr ⟨Val.ofNat (pick k m₁ m₂), ?_, ?_⟩
  · rw [proj_derives_iff he, pick_val]; exact Cleap.Source.Le.refl _
  · refine .atom (s := c * pick k m₁ m₂ + 0) ?_ ?_
    · simp only [linVal, Env.get, PairSound.num?_ofNat]
    · rw [Int.add_zero]; exact hr

/-- **Guard completeness, keeping the valuation** (`Completes.of_keep`): where the source guard
derives success in the realisation, the posted atom is true at the same valuation. -/
theorem GCA {σ : Valuation} (hσ : OK S σ) (hq : S q = some (.data (.prod .nat .nat)))
    (he : (E σ).get x = valOf (a := .pair .nat .nat) σ
      (Prod.L.hole (.prog q) : Prod.L Cleap.Tests.N.L Cleap.Tests.N.L))
    (k : Proj) (c d : Int) (r : Rel) (hd : Derives (E σ) (srcGuard x k c d r) .one) :
    (postedAtom q k c d r).truth σ = true := by
  obtain ⟨m₁, m₂, e₀, e₁, hv⟩ := pair_root hσ hq
  rw [hv] at he
  obtain ⟨w, hw, ha⟩ := Derives.let_iff.mp hd
  obtain ⟨s, hs, hr⟩ := Derives.atom_one_iff.mp ha
  simp only [linVal, Env.get] at hs
  cases hn : w.num? with
  | none => rw [hn] at hs; cases hs
  | some n =>
    rw [hn] at hs
    simp only [Option.some.injEq] at hs
    have hw' := PairSound.eq_ofNat_of_num? hn
    subst hw'
    rw [proj_derives_iff he, pick_val] at hw
    have hnm : n = pick k m₁ m₂ :=
      Cleap.Source.Val.ofNat_injective ((Total.ofNat n).le_eq hw)
    subst hnm
    refine (posted_truth σ q k c d r).mpr ⟨pick k m₁ m₂, ?_, ?_⟩
    · rw [pick_id k e₀ e₁, decode_num']
    · rw [← hs, Int.add_zero] at hr; exact hr

/-! ## A projection of the pair in the result (T3) -/

/-- **Rule `proj`**, soundness: `p.k` against the field hole `.arg k (.prog q)`. -/
theorem FS.proj (hq : S q = some (.data (.prod .nat .nat)))
    (he : ∀ σ, (E σ).get x = valOf (a := .pair .nat .nat) σ
      (Prod.L.hole (.prog q) : Prod.L Cleap.Tests.N.L Cleap.Tests.N.L)) (k : Proj) :
    FS (β := N) S E (k.tm (.var x)) (Cleap.Tests.N.L.hole (.arg k.idx (.prog q))) := by
  intro σ u hσ i
  obtain ⟨m₁, m₂, e₀, e₁, hv⟩ := pair_root hσ hq
  have hx := he σ
  rw [hv] at hx
  have hu : u = Cleap.Tests.N.L.ofVal (pick k m₁ m₂) := by
    have i' := HoleScalar.inst_hole (α := Cleap.Tests.N.L) σ (.arg k.idx (.prog q))
      (Cleap.Tests.N.L.ofVal (pick k m₁ m₂))
      (by rw [pick_id k e₀ e₁]; show _ = KicsLean.Tests.Milestone.num (Cleap.Tests.N.L.toVal _)
          rw [Cleap.Tests.N.L.toVal_ofVal])
    unfold Instance at i i'
    have := i.symm.trans i'
    cases this; rfl
  subst hu
  rw [proj_derives_iff hx, pick_val, PairRoute.enc_ofVal]
  exact Cleap.Source.Le.refl _

/-- **Rule `proj`**, completeness, keeping the valuation. -/
theorem FC.proj (hq : S q = some (.data (.prod .nat .nat)))
    (he : ∀ σ, (E σ).get x = valOf (a := .pair .nat .nat) σ
      (Prod.L.hole (.prog q) : Prod.L Cleap.Tests.N.L Cleap.Tests.N.L)) (k : Proj) :
    FC (β := N) S E (k.tm (.var x)) (Cleap.Tests.N.L.hole (.arg k.idx (.prog q))) := by
  intro σ u hσ d
  obtain ⟨m₁, m₂, e₀, e₁, hv⟩ := pair_root hσ hq
  have hx := he σ
  rw [hv] at hx
  rw [proj_derives_iff hx, pick_val] at d
  have hu : Faithful.enc u = Val.ofNat (pick k m₁ m₂) := (Faithful.total u).le_eq d
  have hu' : u = Cleap.Tests.N.L.ofVal (pick k m₁ m₂) := by
    apply Faithful.injective
    rw [hu, PairRoute.enc_ofVal]
  subst hu'
  exact HoleScalar.inst_hole (α := Cleap.Tests.N.L) σ _ _
    (by rw [pick_id k e₀ e₁]; show _ = KicsLean.Tests.Milestone.num (Cleap.Tests.N.L.toVal _)
        rw [Cleap.Tests.N.L.toVal_ofVal])

end Reader

/-! ## The program side: a guard of an atom, per owner (J3, beside the key equation) -/

section Owner

variable {α β α' β' : Type} [NonDet α] [Normalize α] [Semantics α α'] [Simulates α α']
  [TermTyping α α'] [BranchTerm α α'] [NonDet β] [Normalize β] [Semantics β β']
  [Simulates β β'] [TermTyping β β'] [BranchTerm β β']

/-- The joint meaning of a guard of an atom on a pair: the body's, where the atom is true; failure
elsewhere. Any key `g`. -/
theorem guard_atom_semA (σ : Valuation) (g : ID) (a : LinAtom) (t : Prod.L α β) :
    JointSem.semA σ (Prod.L.guard g (.atom a) t) =
      if a.truth σ = true then JointSem.semA σ t else Sem.fail := rfl

/-- Where the atom is true and the body has no atom, the guard means `w` exactly when the body is
an instance of `w`. -/
theorem guard_atom_value (σ : Valuation) (g : ID) (a : LinAtom) {t : Prod.L α β}
    (ht : BranchTerm.NoAtom t) (w : α' × β') :
    JointSem.semA σ (Prod.L.guard g (.atom a) t) = .value w ↔
      a.truth σ = true ∧ Instance σ t w := by
  rw [guard_atom_semA]
  show (if a.truth σ = true then BranchTerm.semA σ t else Sem.fail) = _ ↔ _
  rw [BranchTerm.noAtom_semA σ ht]
  unfold Instance
  split <;> simp_all

end Owner

end Cleap.Bridge.PairEnvAtom

/-! ## Axioms (pinned) -/

/--
info: 'Cleap.Bridge.PairEnvAtom.GSA' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms Cleap.Bridge.PairEnvAtom.GSA
/--
info: 'Cleap.Bridge.PairEnvAtom.GCA' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms Cleap.Bridge.PairEnvAtom.GCA
