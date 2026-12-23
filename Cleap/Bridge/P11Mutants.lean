import Cleap.Bridge.P11Query

/-!
# Step P11.4: the mutants (I2, I3)

Two mutants of the query `qa` (`Cleap.Bridge.P11Query`), each measured against `qa`'s reader term
`source% qa`, not against its own (Fable's ruling 2b, item 1): through the claims interface a
mutant is measured against its own `source%`, for which it is correct, so the claims interface
refuses a registration for a mutant against `qa`'s term (pinned in `Cleap.Bridge.P11Surface`).
The failures are plain theorems.

* **I2** posts `p.1 ≥ 1` on the second field where the source constrains the first: source
  soundness against `source% qa` fails, with `(0, 1)` named.
* **I3** returns a fresh pair `q`, not `p`: coverage of every observation of `source% qa` still
  holds, and source soundness fails, with `(0, 0)` named. The two are stated apart.
-/

namespace Cleap.Bridge.P11Mutants

open KicsLean Cleap.Bridge
open Cleap.Source (Obs Val Ty Tm Total Derives Env Le)
open Cleap.Std (N)
open Cleap.Std.N
open Cleap.Bridge.P11Query (qa_reads qaS_obs qaAtom qaAtom_truth enc_N σkj)
open KicsLean (num)

/-- **I2**: the atom on the second field. -/
@[logic] def i2 : N × N :=
  let p : N × N := free
  atom!(1 ≤ p.2) &> p

/-- **I3**: the result is a fresh pair, not the constrained one. -/
@[logic] def i3 : N × N :=
  let p : N × N := free
  let q : N × N := free
  atom!(1 ≤ p.1) &> q

/-! ## A soundness failure from one candidate -/

/-- Source soundness fails when some candidate of a round has a valuation that is coherent,
well-typed, satisfies its decisions and atoms, and gives its value an instance whose encoding is
not an observation. The middle premise is decidable and checked by the kernel at each use. -/
theorem not_sound_of_candidate {S : TypingCtx} {e : Tm [] (.pair .nat .nat)}
    {P : Program (Prod.L Cleap.Std.N.L Cleap.Std.N.L)} {sch : ISchedule} {j : Nat}
    {σ : Valuation} {v : N × N} (hcoh : Coherent σ) (hwt : WellTypedValuation S σ)
    (hc : ∃ c ∈ (roundI S 0 sch P j).candidates, satB σ c.answer.branch.map = true ∧
      c.answer.branch.log.all (fun x => x.2.truth σ) = true ∧
      Semantics.sem σ c.answer.value = .value v)
    (hno : ¬ Obs e (Faithful.enc v)) : ¬ SourceSound S e scalarView P := by
  intro h
  obtain ⟨c, hm, hs, ha, hv⟩ := hc
  exact hno (h 0 sch j c hm σ v _
    ⟨hcoh, hwt, (satB_iff _ _).mp hs, fun x hx => List.all_eq_true.mp ha x hx⟩
    hv rfl)

/-- The pairs with first field zero are not observations of `source% Cleap.Bridge.P11Query.qa`. -/
theorem not_obs_qa_zero (j : Nat) : ¬ Obs (source% Cleap.Bridge.P11Query.qa) (.pair (Val.ofNat 0) (Val.ofNat j)) := by
  rw [qa_reads, qaS_obs]
  rintro ⟨k, _, hk, e⟩
  simp only [Val.pair.injEq] at e
  have := Cleap.Source.Val.ofNat_injective e.1
  omega

theorem enc_ofVal (a b : Nat) :
    (Faithful.enc (Cleap.Std.N.L.ofVal a, Cleap.Std.N.L.ofVal b) : Val (.pair .nat .nat)) =
      .pair (Val.ofNat a) (Val.ofNat b) := by
  rw [enc_N, Cleap.Std.N.L.toVal_ofVal, Cleap.Std.N.L.toVal_ofVal]

/-! ## I2 -/

/-- The only data root of I2's context is the pair. -/
theorem i2_ctx_data {p : List Nat} {s : TypeCode} (h : i2.ctx p = some (.data s)) :
    p = [0] ∧ s = .prod .nat .nat := by
  have hp : p = p.reverse.reverse := (List.reverse_reverse p).symm
  simp only [i2.ctx] at h
  generalize p.reverse = q at h hp
  subst hp
  match q, h with
  | [0], h => cases h; exact ⟨rfl, rfl⟩
  | [], h => cases h
  | 0 :: _ :: _, h => cases h
  | (_ + 1) :: _, h => cases h

theorem σkj_wellTyped_i2 (k j : Nat) : WellTypedValuation i2.ctx (σkj k j) :=
  wellTyped_ofRootsT fun p s h => by
    obtain ⟨rfl, rfl⟩ := i2_ctx_data h
    simp only [ite_eq_left, matchesTypeCode, Bool.and_eq_true]
    exact ⟨AtomPaired.matchesTypeCode_num k, AtomPaired.matchesTypeCode_num j⟩

/-- **I2, the named witness**: round 1 of the default schedule has a candidate for which the
valuation with `p = (0, 1)` holds, and which it gives the instance `(0, 1)`. -/
theorem i2_candidate : ∃ c ∈ (roundI i2.ctx 0 defaultSchedule i2.L 1).candidates,
    satB (σkj 0 1) c.answer.branch.map = true ∧
      c.answer.branch.log.all (fun x => x.2.truth (σkj 0 1)) = true ∧
      Semantics.sem (σkj 0 1) c.answer.value =
        .value (Cleap.Std.N.L.ofVal 0, Cleap.Std.N.L.ofVal 1) := by
  decide +kernel

/-- **I2**: source soundness against `source% Cleap.Bridge.P11Query.qa` fails; `(0, 1)` is represented and is not an
observation. -/
theorem i2_unsound : ¬ SourceSound i2.ctx (source% Cleap.Bridge.P11Query.qa) scalarView i2.L :=
  not_sound_of_candidate (Valuation.ofRoots_coherent _) (σkj_wellTyped_i2 0 1) i2_candidate
    (by rw [enc_ofVal]; exact not_obs_qa_zero 1)

/-! ## I3 -/

/-- The valuation with `p = (1, 0)` and `q = (a, b)`. -/
def σ3 (a b : Nat) : Valuation :=
  Valuation.ofRoots fun p =>
    if p = [0] then .app 0 [num 1, num 0] else if p = [1] then .app 0 [num a, num b] else num 0

/-- The data roots of I3's context are the two pairs. -/
theorem i3_ctx_data {p : List Nat} {s : TypeCode} (h : i3.ctx p = some (.data s)) :
    (p = [0] ∨ p = [1]) ∧ s = .prod .nat .nat := by
  have hp : p = p.reverse.reverse := (List.reverse_reverse p).symm
  simp only [i3.ctx] at h
  generalize p.reverse = q at h hp
  subst hp
  match q, h with
  | [0], h => cases h; exact ⟨.inl rfl, rfl⟩
  | [1], h => cases h; exact ⟨.inr rfl, rfl⟩
  | [], h => cases h
  | 0 :: _ :: _, h => cases h
  | 1 :: _ :: _, h => cases h
  | (_ + 2) :: _, h => cases h

theorem σ3_ok (a b : Nat) : Coherent (σ3 a b) ∧ WellTypedValuation i3.ctx (σ3 a b) := by
  refine ⟨Valuation.ofRoots_coherent _, wellTyped_ofRootsT fun p s h => ?_⟩
  obtain ⟨hp, rfl⟩ := i3_ctx_data h
  rcases hp with rfl | rfl
  · simp only [ite_eq_left, matchesTypeCode, Bool.and_eq_true]
    exact ⟨AtomPaired.matchesTypeCode_num 1, AtomPaired.matchesTypeCode_num 0⟩
  · simp only [ite_eq_right (show ([1] : List Nat) ≠ [0] by decide), ite_eq_left, matchesTypeCode,
      Bool.and_eq_true]
    exact ⟨AtomPaired.matchesTypeCode_num a, AtomPaired.matchesTypeCode_num b⟩

/-- **I3, the named witness**: round 1 of the default schedule has a candidate for which the
valuation with `p = (1, 0)`, `q = (0, 0)` holds, and which it gives the instance `(0, 0)`. -/
theorem i3_candidate : ∃ c ∈ (roundI i3.ctx 0 defaultSchedule i3.L 1).candidates,
    satB (σ3 0 0) c.answer.branch.map = true ∧
      c.answer.branch.log.all (fun x => x.2.truth (σ3 0 0)) = true ∧
      Semantics.sem (σ3 0 0) c.answer.value =
        .value (Cleap.Std.N.L.ofVal 0, Cleap.Std.N.L.ofVal 0) := by
  decide +kernel

/-- **I3, the soundness failure**: source soundness against `source% Cleap.Bridge.P11Query.qa` fails; `(0, 0)` is
represented and is not an observation. -/
theorem i3_unsound : ¬ SourceSound i3.ctx (source% Cleap.Bridge.P11Query.qa) scalarView i3.L :=
  not_sound_of_candidate (σ3_ok 0 0).1 (σ3_ok 0 0).2 i3_candidate
    (by rw [enc_ofVal]; exact not_obs_qa_zero 0)

/-- I3 at every fuel: the guard of the atom on `p`'s first field above the hole of `q`. -/
theorem i3_L (n : Nat) : i3.L n Supply.root =
    Prod.L.guard (.prog [2]) (.atom qaAtom) (NonDet.hole (.prog [1])) := by
  cases n <;> rfl

/-- Every pair of numbers is an observation of I3's own reader term. -/
theorem i3_obs (k j : Nat) : Obs (source% i3) (.pair (Val.ofNat k) (Val.ofNat j)) := by
  refine ⟨.pair (Total.ofNat k) (Total.ofNat j),
    .let_ (u := .pair (Val.ofNat 1) (Val.ofNat 0)) .free
      (.let_ (u := .pair (Val.ofNat k) (Val.ofNat j)) .free
        (.guard (.let_ (u := Val.ofNat 1) (.fst (.var (.pair (Le.refl _) .bot))) ?_)
          (.var (Le.refl _))))⟩
  exact .atom rfl (by decide)

/-- Every pair is a joint answer of I3. -/
theorem i3_answersA (b : N × N) : answersA i3.ctx i3.L b := by
  obtain ⟨b₁, b₂⟩ := b
  let σ := σ3 (Cleap.Std.N.L.toVal b₁) (Cleap.Std.N.L.toVal b₂)
  refine ⟨0, σ, (σ3_ok _ _).1, (σ3_ok _ _).2, ?_⟩
  rw [i3_L]
  have ht : qaAtom.truth σ = true := (qaAtom_truth _).mpr ⟨1, KicsLean.N.L.decode_num 1, Nat.le_refl 1⟩
  show (if qaAtom.truth σ = true then BranchTerm.semA σ (NonDet.hole (.prog [1]) :
    Prod.L Cleap.Std.N.L Cleap.Std.N.L) else Sem.fail) = _
  rw [ite_eq_left ht]
  refine (Cleap.Std.ProdProjSem.hole_semA_iff _ _ _).mpr ⟨_, _, rfl, ?_, ?_⟩
  · show (KicsLean.N.L.decode (num _)).map Cleap.Std.N.L.ofVal = _
    rw [KicsLean.N.L.decode_num, Option.map_some, Cleap.Std.N.L.ofVal_toVal]
  · show (KicsLean.N.L.decode (num _)).map Cleap.Std.N.L.ofVal = _
    rw [KicsLean.N.L.decode_num, Option.map_some, Cleap.Std.N.L.ofVal_toVal]

/-- I3's joint source theorem against its **own** reader term: every pair, on both sides. -/
theorem i3_sourceA : SourceLevelA i3.ctx (source% i3) Faithful.enc i3.L := fun b =>
  ⟨fun _ => i3_answersA b, fun _ => by rw [enc_N]; exact i3_obs _ _⟩

/-- **I3, the coverage that survives**: every observation of `source% Cleap.Bridge.P11Query.qa` is covered by I3 at the
default schedule, because I3's own observations are every pair. -/
theorem i3_covers_qa : Covered i3.ctx defaultSchedule (source% Cleap.Bridge.P11Query.qa) scalarView i3.L := by
  intro v hv
  have hown : Covered i3.ctx defaultSchedule (source% i3) scalarView i3.L :=
    Covered.of_sourceLevelA defaultSchedule defaultSchedule_resource defaultSchedule_leaf i3.R
      i3.good i3.typed i3.keyCons i3.legal i3.bbranching i3_sourceA
  rw [qa_reads, qaS_obs] at hv
  obtain ⟨k, j, -, rfl⟩ := hv
  exact hown _ (i3_obs k j)

/-! **Pin: the claims interface refuses a mutant measured against `qa`'s term.** Registering I3's
surviving coverage as I3's `covered` claim is refused: its specification is not I3's reader term,
and a supplied specification needs registered view laws. -/

/--
error: logic: `Cleap.Bridge.P11Mutants.i3_covers_qa` states `covered` of a supplied specification, and `Cleap.Bridge.P11Mutants.i3` has no registered laws of its view (`@[logic_view Cleap.Bridge.P11Mutants.i3]` on a `Cleap.Bridge.ViewLaws` theorem: projection, anchoring and correspondence, Z6 and Z7 of doc/TASK-B4.md)
-/
#guard_msgs in
attribute [logic_capability i3 covered] i3_covers_qa

/-! Axioms of the main statements: only `propext` and `Quot.sound`. -/

/-- info: 'Cleap.Bridge.P11Mutants.i2_unsound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms i2_unsound

/-- info: 'Cleap.Bridge.P11Mutants.i3_unsound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms i3_unsound

/-- info: 'Cleap.Bridge.P11Mutants.i3_covers_qa' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms i3_covers_qa

end Cleap.Bridge.P11Mutants
