import Cleap.Meta.PairGen
import Cleap.Std.Prod
import Cleap.Bridge.CoverJoint
import Cleap.Bridge.PairRoute
import Cleap.Bridge.FaithfulProd
import Cleap.Bridge.PairSound
import Cleap.Std.Ground

namespace Cleap.Bridge.P11Query

open KicsLean Cleap.Bridge
open Cleap.Source (Obs Val Ty Tm Total Derives Env Le Var Rel linVal)
open Cleap.Tests (N)
open Cleap.Tests.N
open Cleap.Tests.AtomSurface (gn val)

/-- **The query** (doc/TASK-P11.md): a free pair `p` of two numbers, with `p.0 ≥ 1`, returning `p`. -/
@[logic] def qa : N × N :=
  let p : N × N := free
  atom!(1 ≤ p.1) &> p

/-- The reader's term: the atom on the first field is read with that field bound by `let`
(Fable's ruling 2b), around the atom alone. -/
def qaS : Tm [] (.pair .nat .nat) :=
  .let_ .free (.guard (.let_ (.fst (.var .here)) (.atom .le [(-1, .here)] 1)) (.var .here))

theorem qa_reads : source% qa = qaS := rfl

/-- **What the reader's term means** (a fact about the specification, by hand): the observations
of `source% qa` are exactly the pairs `(k, j)` with `k ≥ 1`. -/
theorem qaS_obs (v : Val (.pair .nat .nat)) :
    Obs qaS v ↔ ∃ k j, 1 ≤ k ∧ v = .pair (Val.ofNat k) (Val.ofNat j) := by
  constructor
  · rintro ⟨ht, h⟩
    obtain ⟨u, -, hb⟩ := Derives.let_iff.mp h
    rcases Derives.guard_iff.mp hb with h | ⟨hc, hv⟩
    · exact absurd h ht.ne_bot
    · have hu : v = u := ht.le_eq (Derives.var_iff.mp hv)
      subst hu
      obtain ⟨w, hw, ha⟩ := Derives.let_iff.mp hc
      obtain ⟨s, hs, hr⟩ := Derives.atom_one_iff.mp ha
      simp only [linVal, Env.get] at hs
      cases hn : w.num? with
      | none => rw [hn] at hs; cases hs
      | some n =>
        rw [hn] at hs
        simp only [Option.some.injEq] at hs
        subst hs
        have hk : 1 ≤ n := by simp only [Rel.test, decide_eq_true_eq] at hr; omega
        have hw' := PairSound.eq_ofNat_of_num? hn
        subst hw'
        rcases Derives.fst_iff.mp hw with h0 | hp
        · rw [PairSound.num?_ofNat] at hn; exact absurd h0 (by cases n <;> simp [Val.ofNat] at *)
        · have hle := Derives.var_iff.mp hp
          simp only [Env.get] at hle
          cases ht with
          | pair t₁ t₂ =>
            cases hle with
            | pair h₁ _ =>
              have e₁ := (Total.ofNat n).le_eq h₁
              obtain ⟨j, rfl⟩ := t₂.exists_ofNat
              exact ⟨n, j, hk, by rw [← e₁]⟩
  · rintro ⟨k, j, hk, rfl⟩
    refine ⟨.pair (Total.ofNat k) (Total.ofNat j), .let_ (u := .pair (Val.ofNat k) (Val.ofNat j))
      .free (.guard (.let_ (u := Val.ofNat k) (.fst (.var (.pair (Le.refl _) .bot))) ?_)
        (.var (Le.refl _)))⟩
    refine .atom (s := -1 * k + 0) ?_ ?_
    · simp only [linVal, Env.get, PairSound.num?_ofNat]
    · simp only [Rel.test, decide_eq_true_eq]; omega

/-! ## The program's joint meaning -/

/-- The atom `p.0 ≥ 1` as the program posts it: on the first field's ID of the pair hole. -/
def qaAtom : LinAtom := ⟨[(.arg 0 (.prog [0]), -1)], 1, .le⟩

/-- The program at every fuel: the guard of the atom above the pair hole. -/
theorem qa_L (n : Nat) :
    qa.L n Supply.root = Prod.L.guard (.prog [1]) (.atom qaAtom) (NonDet.hole (.prog [0])) := by
  cases n <;> rfl

theorem decode_gn : ∀ k, KicsLean.N.L.decode (gn k) = some k
  | 0 => rfl
  | k + 1 => by show (KicsLean.N.L.decode (gn k)).map (· + 1) = _; rw [decode_gn k]; rfl

theorem qaAtom_truth (σ : Valuation) : qaAtom.truth σ = true ↔
    ∃ k, KicsLean.N.L.decode (σ (.arg 0 (.prog [0]))) = some k ∧ 1 ≤ k := by
  constructor
  · intro h
    simp only [LinAtom.truth, LinAtom.truthR, qaAtom, LinAtom.sumRead] at h
    cases hd : KicsLean.N.L.decode (σ (.arg 0 (.prog [0]))) with
    | none => rw [hd] at h; simp at h
    | some k =>
      rw [hd] at h
      simp only [LinAtom.relHolds, decide_eq_true_eq] at h
      exact ⟨k, rfl, by omega⟩
  · rintro ⟨k, hd, hk⟩
    simp only [LinAtom.truth, LinAtom.truthR, qaAtom, LinAtom.sumRead, hd, LinAtom.relHolds,
      decide_eq_true_eq]
    omega

/-- A number hole means the decoding of its term. -/
theorem nhole_semA (σ : Valuation) (i : ID) :
    BranchTerm.semA σ (NonDet.hole i : Cleap.Tests.N.L) =
      .ofOption ((KicsLean.N.L.decode (σ i)).map Cleap.Tests.N.L.ofVal) :=
  Cleap.Std.ProdProjSem.field_hole_semA σ i

/-- **The joint meaning of the program**: a value `b` exactly when the atom holds and the pair hole
means `b`. -/
theorem qa_semA (σ : Valuation) (n : Nat) (b : N × N) :
    BranchTerm.semA σ (qa.L n Supply.root) = .value b ↔
      qaAtom.truth σ = true ∧ BranchTerm.semA σ (NonDet.hole (.prog [0]) : Prod.L Cleap.Tests.N.L Cleap.Tests.N.L) = .value b := by
  rw [qa_L]
  show (if qaAtom.truth σ = true then BranchTerm.semA σ
    (NonDet.hole (.prog [0]) : Prod.L Cleap.Tests.N.L Cleap.Tests.N.L) else Sem.fail) = _ ↔ _
  split <;> simp_all

/-- The only data root of the generated context is the pair `p`. -/
theorem qa_ctx_data {p : List Nat} {s : TypeCode} (h : qa.ctx p = some (.data s)) :
    p = [0] ∧ s = .prod .nat .nat := by
  have hp : p = p.reverse.reverse := (List.reverse_reverse p).symm
  simp only [qa.ctx] at h
  generalize p.reverse = q at h hp
  subst hp
  match q, h with
  | [0], h => cases h; exact ⟨rfl, rfl⟩
  | [], h => cases h
  | 0 :: _ :: _, h => cases h
  | (_ + 1) :: _, h => cases h

/-- The pair is `(k, j)`; every other root is zero. -/
def σkj (k j : Nat) : Valuation :=
  Valuation.ofRoots fun p => if p = [0] then .app 0 [gn k, gn j] else gn 0

theorem σkj_ok (k j : Nat) : Coherent (σkj k j) ∧ WellTypedValuation qa.ctx (σkj k j) := by
  refine ⟨Valuation.ofRoots_coherent _, wellTyped_ofRootsT fun p s h => ?_⟩
  obtain ⟨rfl, rfl⟩ := qa_ctx_data h
  simp only [if_pos, matchesTypeCode, Bool.and_eq_true]
  exact ⟨AtomPaired.matchesTypeCode_gn k, AtomPaired.matchesTypeCode_gn j⟩

/-- **The joint answers of the program**: the pairs whose first field is at least one. -/
theorem qa_answersA (b : N × N) : answersA qa.ctx qa.L b ↔ 1 ≤ Cleap.Tests.N.L.toVal b.1 := by
  constructor
  · rintro ⟨n, σ, hc, -, h⟩
    obtain ⟨ht, hh⟩ := (qa_semA σ n b).mp h
    obtain ⟨k, hk, h1⟩ := (qaAtom_truth σ).mp ht
    have h0 := (Cleap.Std.ProdProjSem.hole_fields hc hh).1
    rw [nhole_semA, hk] at h0
    simp only [Option.map_some, Sem.ofOption, Sem.value.injEq] at h0
    rw [← h0, Cleap.Tests.N.L.toVal_ofVal]
    exact h1
  · intro hb
    obtain ⟨b₁, b₂⟩ := b
    refine ⟨0, σkj (Cleap.Tests.N.L.toVal b₁) (Cleap.Tests.N.L.toVal b₂), (σkj_ok _ _).1,
      (σkj_ok _ _).2, ?_⟩
    refine (qa_semA _ 0 _).mpr ⟨(qaAtom_truth _).mpr ⟨_, decode_gn _, hb⟩, ?_⟩
    refine (Cleap.Std.ProdProjSem.hole_semA_iff _ _ _).mpr ⟨_, _, rfl, ?_, ?_⟩
    · show (KicsLean.N.L.decode (gn _)).map Cleap.Tests.N.L.ofVal = _
      rw [decode_gn, Option.map_some, Cleap.Tests.N.L.ofVal_toVal]
    · show (KicsLean.N.L.decode (gn _)).map Cleap.Tests.N.L.ofVal = _
      rw [decode_gn, Option.map_some, Cleap.Tests.N.L.ofVal_toVal]

/-- The registered encoding of a pair of numbers. -/
theorem enc_N (b : N × N) : (Faithful.enc b : Val (.pair .nat .nat)) =
    .pair (Val.ofNat (Cleap.Tests.N.L.toVal b.1)) (Val.ofNat (Cleap.Tests.N.L.toVal b.2)) := by
  obtain ⟨b₁, b₂⟩ := b
  rw [enc_pair, ← PairRoute.enc_ofVal, ← PairRoute.enc_ofVal, Cleap.Tests.N.L.ofVal_toVal,
    Cleap.Tests.N.L.ofVal_toVal]

/-- **The joint source theorem of `qa`** (by hand until step P11.6 generates it; Fable's ruling
2b): the reader's term observes exactly the encoded joint answers of the program. -/
theorem qa_sourceA : SourceLevelA qa.ctx (source% qa) Faithful.enc qa.L := by
  intro b
  rw [qa_reads, qaS_obs, qa_answersA, enc_N]
  constructor
  · rintro ⟨k, j, hk, h⟩
    simp only [Val.pair.injEq] at h
    rw [Cleap.Source.Val.ofNat_injective h.1]; exact hk
  · intro hb
    exact ⟨_, _, hb, rfl⟩

attribute [logic_capability qa source] qa_sourceA

/-! ## The claims (P11.2, P11.3) -/

/-- **G3, certification**: an instance of the universal theorem at the generated goodness and
typing, at the pair type. -/
@[logic_capability qa certified]
theorem qa_certified : Certified qa.ctx qa.L := Certified.of_good_typed qa.good qa.typed

/-- **Source soundness**: an instance of the universal theorem at the joint source theorem. -/
@[logic_capability qa sound]
theorem qa_sound : SourceSound qa.ctx (source% qa) scalarView qa.L :=
  SourceSound.of_sourceLevelA qa.good qa.typed qa_sourceA

/-- **G4, coverage** at the default schedule: an instance of the universal theorem
(`Covered.of_sourceLevelA`) at the generated evidence, the schedule's two facts and the joint
source theorem. -/
@[logic_capability qa covered]
theorem qa_covered : Covered qa.ctx defaultSchedule (source% qa) scalarView qa.L :=
  Covered.of_sourceLevelA defaultSchedule defaultSchedule_resource defaultSchedule_leaf qa.R
    qa.good qa.typed qa.keyCons qa.legal qa.bbranching qa_sourceA




end Cleap.Bridge.P11Query
