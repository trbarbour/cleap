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




/-! ## M3: one valuation at every witness (G3) -/

/-- **G3, M3.** At every witnessed entry of every stream (every schedule, fee slice, stopping mode
and list of indices): one valuation satisfies the branch's decisions and raw log, meets the
certificate for the returned model, gives the probe's own value the joint instance `v`, and reads
the pair hole and both its opened fields as `v`; the first field is at least one. From the
registered certification and the pair hole's meaning (`Cleap.Std.ProdProjSem.hole_fields`). -/
theorem qa_witnessed {slice : Nat} {sch : ISchedule} {stop : Bool} {js : List Nat} {j n : Nat}
    {c : Candidate (Prod.L Cleap.Tests.N.L Cleap.Tests.N.L)} {m : List Int}
    (h : (j, n, c) ∈ (searchIStages qa.ctx slice sch stop qa.L js IRounds.start).witnesses)
    (hl : c.label = .witnessed m) :
    ∃ (σ : Valuation) (v : N × N), c.answer.branch.Holds qa.ctx σ ∧
      Instance σ c.answer.value v ∧ ModelCert σ c.answer.branch.log.cols m ∧
      BranchTerm.semA σ (NonDet.hole (.prog [0]) : Prod.L Cleap.Tests.N.L Cleap.Tests.N.L) =
        .value v ∧
      KicsLean.N.L.decode (σ (.arg 0 (.prog [0]))) = some (Cleap.Tests.N.L.toVal v.1) ∧
      KicsLean.N.L.decode (σ (.arg 1 (.prog [0]))) = some (Cleap.Tests.N.L.toVal v.2) ∧
      1 ≤ Cleap.Tests.N.L.toVal v.1 := by
  obtain ⟨σ, v, hH, hI, hs, hM, -⟩ := qa_certified slice sch stop js j n c m h hl
  obtain ⟨ht, hh⟩ := (qa_semA σ n v).mp hs
  obtain ⟨k, hk, h1⟩ := (qaAtom_truth σ).mp ht
  obtain ⟨f₀, f₁⟩ := Cleap.Std.ProdProjSem.hole_fields hH.coherent hh
  rw [nhole_semA] at f₀ f₁
  have d₀ : KicsLean.N.L.decode (σ (.arg 0 (.prog [0]))) = some (Cleap.Tests.N.L.toVal v.1) := by
    rw [hk] at f₀ ⊢
    simp only [Option.map_some, Sem.ofOption, Sem.value.injEq] at f₀
    rw [← f₀, Cleap.Tests.N.L.toVal_ofVal]
  have d₁ : KicsLean.N.L.decode (σ (.arg 1 (.prog [0]))) = some (Cleap.Tests.N.L.toVal v.2) := by
    cases hd : KicsLean.N.L.decode (σ (.arg 1 (.prog [0]))) with
    | none => rw [hd] at f₁; cases f₁
    | some k' =>
      rw [hd] at f₁
      simp only [Option.map_some, Sem.ofOption, Sem.value.injEq] at f₁
      rw [← f₁, Cleap.Tests.N.L.toVal_ofVal]
  rw [hk, Option.some.injEq] at d₀
  exact ⟨σ, v, hH, hI, hM, hh, by rw [hk, d₀], d₁, d₀ ▸ h1⟩

/-! ## M4 in the user's terms -/

/-- **G4, M4 in the user's terms**: for every `k ≥ 1` and every `j`, the pair `(k, j)` is covered at
the default schedule. From the registered coverage and the characterisation of the reader's term. -/
theorem qa_covers (k j : Nat) (hk : 1 ≤ k) :
    CoversObs qa.ctx defaultSchedule qa.L scalarView (.pair (Val.ofNat k) (Val.ofNat j)) :=
  qa_covered _ (qa_reads ▸ (qaS_obs _).mpr ⟨k, j, hk, rfl⟩)

/-- The source excludes every pair whose first field is zero. -/
theorem qa_excludes (j : Nat) : ¬ Obs (source% qa) (.pair (Val.ofNat 0) (Val.ofNat j)) := by
  rw [qa_reads, qaS_obs]
  rintro ⟨k, j', hk, h⟩
  simp only [Val.pair.injEq] at h
  have := Cleap.Source.Val.ofNat_injective h.1
  omega


/-! ## I1: a solver model with `p.0 = 3` -/

/-- The leaf of the query's round (`i1_round`): the pair opened at the post (step S9), `p.0 ≥ 1`
posted on its first field. -/
def qaLeaf : Branch := ⟨[(.prog [0], .ctor 0 2)], [(.prog [1], qaAtom)]⟩

/-- Round 1 of the default schedule has one candidate, at `qaLeaf`, witnessed with `p.0 = 1`. -/
theorem i1_round : (roundI qa.ctx 0 defaultSchedule qa.L 1).candidates.map
    (fun c => (c.answer.branch.map, c.answer.branch.log,
      match c.label with | .witnessed m => some m | .unresolved => none)) =
    [(qaLeaf.map, qaLeaf.log, some [1])] := by
  decide +kernel

/-- A solver that proposes `p.0 = 3`. -/
def solver3 : List Linear.Atom → Linear.Verdict := fun _ => .model [3]

theorem i1_leaf : leafLabel qa.ctx solver3 4 qaLeaf = some (.witnessed [3]) := by
  decide +kernel

/-- **I1, the one valuation**: the valuation with `p = (3, 0)` holds for the leaf, meets the
certificate for the model `[3]`, and gives the pair hole the instance `(3, 0)`: both fields are
read from it. -/
theorem i1_three_zero : qaLeaf.Holds qa.ctx (σkj 3 0) ∧ ModelCert (σkj 3 0) qaLeaf.log.cols [3] ∧
    Instance (σkj 3 0) (NonDet.hole (.prog [0]) : Prod.L Cleap.Tests.N.L Cleap.Tests.N.L)
      (Cleap.Tests.N.L.ofVal 3, Cleap.Tests.N.L.ofVal 0) := by
  refine ⟨⟨(σkj_ok 3 0).1, (σkj_ok 3 0).2, (satB_iff _ _).mp (by decide +kernel), ?_⟩, ?_, ?_⟩
  · intro e he
    simp only [qaLeaf, List.mem_singleton] at he
    subst he
    exact (qaAtom_truth _).mpr ⟨3, decode_gn 3, by decide⟩
  · refine ⟨fun i hi => ?_, fun k hk => ?_⟩
    · have hc : qaLeaf.log.cols = [.arg 0 (.prog [0])] := by decide +kernel
      rw [hc, List.mem_singleton] at hi
      subst hi
      decide +kernel
    · have hc : qaLeaf.log.cols = [.arg 0 (.prog [0])] := by decide +kernel
      rw [hc] at hk ⊢
      match k, hk with
      | 0, _ => decide +kernel
  · show BranchTerm.semA (σkj 3 0) (NonDet.hole (.prog [0]) : Prod.L Cleap.Tests.N.L Cleap.Tests.N.L) = _
    exact (Cleap.Std.ProdProjSem.hole_semA_iff _ _ _).mpr ⟨_, _, rfl, rfl, rfl⟩

/-- **I1, every valuation of the witness**: any valuation that holds for the leaf, meets the
certificate for `[3]` and gives the pair hole an instance gives it one whose first field is three. -/
theorem i1_first (σ : Valuation) (v : N × N) (hH : qaLeaf.Holds qa.ctx σ)
    (hM : ModelCert σ qaLeaf.log.cols [3])
    (hI : Instance σ (NonDet.hole (.prog [0]) : Prod.L Cleap.Tests.N.L Cleap.Tests.N.L) v) :
    v.1 = Cleap.Tests.N.L.ofVal 3 := by
  have hs : BranchTerm.semA σ (NonDet.hole (.prog [0]) : Prod.L Cleap.Tests.N.L Cleap.Tests.N.L) =
      .value v := hI
  have f₀ := (Cleap.Std.ProdProjSem.hole_fields hH.coherent hs).1
  rw [nhole_semA] at f₀
  have hc : qaLeaf.log.cols = [.arg 0 (.prog [0])] := by decide +kernel
  obtain ⟨hN, he⟩ := hM
  rw [hc] at hN he
  have h0 := he 0 (by decide)
  have hn := hN (.arg 0 (.prog [0])) (by decide)
  simp only [Linear.envAt, Linear.envOf] at h0
  cases hd : KicsLean.N.L.decode (σ (.arg 0 (.prog [0]))) with
  | none => rw [hd] at hn; cases hn
  | some k =>
    have : ([.arg 0 (.prog [0])] : List ID)[0]? = some (.arg 0 (.prog [0])) := rfl
    rw [this, Option.bind_some, hd] at h0
    simp at h0
    rw [hd] at f₀
    simp only [Option.map_some, Sem.ofOption, Sem.value.injEq] at f₀
    rw [← f₀, show k = 3 by omega]

/-! Axioms of the main statements: only `propext` and `Quot.sound`. -/

/-- info: 'Cleap.Bridge.P11Query.qa_sourceA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms qa_sourceA

/-- info: 'Cleap.Bridge.P11Query.qa_certified' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms qa_certified

/-- info: 'Cleap.Bridge.P11Query.qa_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms qa_sound

/-- info: 'Cleap.Bridge.P11Query.qa_covered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms qa_covered

/-- info: 'Cleap.Bridge.P11Query.qa_witnessed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms qa_witnessed

/-- info: 'Cleap.Bridge.P11Query.qa_covers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms qa_covers

/-- info: 'Cleap.Bridge.P11Query.qa_excludes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms qa_excludes

/-- info: 'Cleap.Bridge.P11Query.i1_three_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms i1_three_zero

/-- info: 'Cleap.Bridge.P11Query.i1_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms i1_first

/-! ## I7: the record of the query

The three directions apart; the schedule, the closer and the facts named. The joint source theorem
and what it rests on are listed as evidence by hand: I7's "no hand evidence for the query" is not
met before P11.6 (doc/reports/REPORT-P11.md). -/

/--
info: Cleap.Bridge.P11Query.qa: program Cleap.Bridge.P11Query.qa.L; typing context: generated (Cleap.Bridge.P11Query.qa.ctx)
  relation proved: joint (source, certified, covered, sound)
  classification (the reader's, of the query): joint (`Cleap.Bridge.P11Query.qa.L` may post an atom)
  source: Cleap.Bridge.P11Query.qa_sourceA; declaration: by hand; registration: by hand (an attribute); evidence: [Cleap.Bridge.P11Query.qa_sourceA, Cleap.Bridge.instFaithfulProd, Cleap.Tests.N, Cleap.Source.Ty.nat, Cleap.Bridge.instFaithfulNNat, Cleap.Bridge.P11Query.qa.typed]; axioms: propext + Quot.sound
  certified: Cleap.Bridge.P11Query.qa_certified; scope: every witnessed entry, at every schedule, stopping mode, list of indices and fee slice; typed certification: the conjunction with typing (`Cleap.Bridge.P11Query.qa.typed`, generated); declaration: by hand; registration: by hand (an attribute); evidence by hand: [Cleap.Bridge.P11Query.qa_certified]; generated: [Cleap.Bridge.P11Query.qa.good, Cleap.Bridge.P11Query.qa.typed]; kind: an instance of the universal theorem `Cleap.Bridge.Certified.of_good_typed` at `Cleap.Bridge.P11Query.qa.good`, `Cleap.Bridge.P11Query.qa.typed`; direct premises (one application of `Cleap.Bridge.Certified.of_good_typed`): generated 2, schedule evidence 0, by hand 0; transitive: generated 2, reusable 0, by hand for the query 0; axioms: propext + Quot.sound; typed certification axioms (with `Cleap.Bridge.P11Query.qa.typed`): propext + Quot.sound
  covered: Cleap.Bridge.P11Query.qa_covered; specification: the reader's term `source% Cleap.Bridge.P11Query.qa` with the registered encoding; observations: every observation of the specification (a universal statement); schedule: Cleap.Bridge.defaultSchedule (closer: Linear.intervalCloser); threshold: per observation and fee slice; declaration: by hand; registration: by hand (an attribute); evidence by hand: [Cleap.Bridge.P11Query.qa_covered, Cleap.Bridge.P11Query.qa_sourceA, Cleap.Bridge.P11Query.qa_reads, Cleap.Bridge.P11Query.qaS_obs, Cleap.Bridge.P11Query.qa_answersA, Cleap.Bridge.P11Query.enc_N, Cleap.Bridge.P11Query.qa_semA, Cleap.Bridge.P11Query.qaAtom_truth, Cleap.Bridge.P11Query.nhole_semA, Cleap.Bridge.P11Query.σkj_ok, Cleap.Bridge.P11Query.decode_gn, Cleap.Bridge.P11Query.qa_ctx_data, Cleap.Bridge.P11Query.qa_L, Cleap.Bridge.instFaithfulProd, Cleap.Tests.N, Cleap.Source.Ty.nat, Cleap.Bridge.instFaithfulNNat]; generated: [Cleap.Tests.N.L.instLawfulBProbe, Cleap.Tests.N.L.instLegalProbe, Cleap.Tests.N.L.instDemandScoped, Cleap.Bridge.P11Query.qa.R, Cleap.Bridge.P11Query.qa.good, Cleap.Bridge.P11Query.qa.typed, Cleap.Bridge.P11Query.qa.keyCons, Cleap.Bridge.P11Query.qa.legal, Cleap.Bridge.P11Query.qa.bbranching, Cleap.Tests.N.L.ofVal_toVal, Cleap.Tests.N.L.toVal_ofVal]; kind: an instance of the universal theorem `Cleap.Bridge.Covered.of_sourceLevelA` at `Cleap.Bridge.defaultSchedule`, `Cleap.Bridge.defaultSchedule_resource`, `Cleap.Bridge.defaultSchedule_leaf`, `Cleap.Bridge.P11Query.qa.R`, `Cleap.Bridge.P11Query.qa.good`, `Cleap.Bridge.P11Query.qa.typed`, `Cleap.Bridge.P11Query.qa.keyCons`, `Cleap.Bridge.P11Query.qa.legal`, `Cleap.Bridge.P11Query.qa.bbranching`, `Cleap.Bridge.P11Query.qa_sourceA`; direct premises (one application of `Cleap.Bridge.Covered.of_sourceLevelA`): generated 5, schedule evidence 2, by hand 4; transitive: generated 11, reusable 4, by hand for the query 12 (estimated where no `@[logic_evidence]` states it); axioms: propext + Quot.sound
  sound: Cleap.Bridge.P11Query.qa_sound; specification: the reader's term `source% Cleap.Bridge.P11Query.qa` with the registered encoding; candidates: every candidate of every round, at every schedule and fee slice, under every valuation and instance it represents; declaration: by hand; registration: by hand (an attribute); evidence by hand: [Cleap.Bridge.P11Query.qa_sound, Cleap.Bridge.P11Query.qa_sourceA, Cleap.Bridge.P11Query.qa_reads, Cleap.Bridge.P11Query.qaS_obs, Cleap.Bridge.P11Query.qa_answersA, Cleap.Bridge.P11Query.enc_N, Cleap.Bridge.P11Query.qa_semA, Cleap.Bridge.P11Query.qaAtom_truth, Cleap.Bridge.P11Query.nhole_semA, Cleap.Bridge.P11Query.σkj_ok, Cleap.Bridge.P11Query.decode_gn, Cleap.Bridge.P11Query.qa_ctx_data, Cleap.Bridge.P11Query.qa_L, Cleap.Bridge.instFaithfulProd, Cleap.Tests.N, Cleap.Source.Ty.nat, Cleap.Bridge.instFaithfulNNat]; generated: [Cleap.Bridge.P11Query.qa.good, Cleap.Bridge.P11Query.qa.typed, Cleap.Tests.N.L.ofVal_toVal, Cleap.Tests.N.L.toVal_ofVal]; kind: an instance of the universal theorem `Cleap.Bridge.SourceSound.of_sourceLevelA` at `Cleap.Bridge.P11Query.qa.good`, `Cleap.Bridge.P11Query.qa.typed`, `Cleap.Bridge.P11Query.qa_sourceA`; direct premises (one application of `Cleap.Bridge.SourceSound.of_sourceLevelA`): generated 2, schedule evidence 0, by hand 2; transitive: generated 4, reusable 4, by hand for the query 12 (estimated where no `@[logic_evidence]` states it); axioms: propext + Quot.sound
  certified and covered (the literal conjunction of the two, not correctness): derived (`Cleap.Bridge.certified_covered`), for every observation, not registered
  correct: correct for the reader's relation (`source% Cleap.Bridge.P11Query.qa` with the registered encoding); schedule: Cleap.Bridge.defaultSchedule; assembled: Cleap.Bridge.Correct.of_claims Cleap.Bridge.P11Query.qa_certified Cleap.Bridge.P11Query.qa_sound Cleap.Bridge.P11Query.qa_covered; axioms: propext + Quot.sound
-/
#guard_msgs in #logic_record qa

end Cleap.Bridge.P11Query
