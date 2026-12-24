import Cleap.Bridge.V11Tests
-- These tests pin the long reports (step U1.3: the short mode is the default).
set_option cleap.messages.long true

/-!
# Step V14 tests: the joint reader's atoms of several terms; the independent-pair mutant
(doc/TASK-V14.md)

* **T1** (R1, D1): `ip` returns `(p, q)` for an independent `q`, against the diagonal query
  `Cleap.Bridge.V11Tests.t3` (`(p, p)`). Round 1 of the default schedule has a candidate whose
  valuation represents `((1, 0), (0, 0))`, off the diagonal (`ip_candidate`, computed by the
  kernel), and every observation of `t3`'s term is on the diagonal (through `t3`'s generated
  source theorem): source soundness against `t3`'s term fails (`ip_unsound`). The emitter
  generates `ip`'s own theorem; registered as `t3`'s `source`, it is refused. The diagonal query
  still passes (`V11Tests`, unchanged).
* **T2** (R2, D3): atoms with a repeated field (`r2`), two different fields (`r3`), opposite
  coefficients (`r4`) and a zero coefficient (`r5`): each a generated joint source theorem and
  generated claims at the default schedule.
* **T3** (R3): for `r4` and `r5` the lifted term still demands the field (the posted atom keeps
  every operand, by a proved equation), and so does the reader's term. The mutant emitter option
  `logic.pairSource.mutantDropCancelled` (drop the operands whose coefficients cancel or are zero)
  makes `#logic_pair_source` refuse both (the run is recorded below and in REPORT-V14).
* **T4** (R4): an atom on a field whose type has no arithmetic is refused by name, by the surface
  (an operand of type `Bool`) and by the emitter's own check (`requireAtomField` on `Bit.L`).
* **T5**: V11's tests are unchanged (`Cleap.Bridge.V11Tests`).
* **R7**: a private unknown beside the guard is served since step G17.2. A pair of pairs on one root and an atom on
  fields of two pairs stay refused, each pinned; the alias queries stay pinned in `V11Tests`.
-/

namespace Cleap.Bridge.V14Tests

open KicsLean Cleap.Bridge
open Cleap.Source (Obs Val Ty Tm Total Derives Env Le)
open Cleap.Std (N)
open Cleap.Std.N
open KicsLean (num)

/-! ## T1: the independent-pair mutant -/

/-- **The mutant**: the atom constrains `p`, and the result pairs `p` with an independent `q`. -/
@[logic] def ip : (N × N) × (N × N) :=
  let p : N × N := free
  let q : N × N := free
  atom!(1 ≤ p.1) &> (p, q)

/--
info: Cleap.Bridge.V14Tests.ip.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.V14Tests.ip.guard_shape; realisation: binding 1: free, the pair hole on [0], binding 2: free, the pair hole on [1]
guard: an atom on field 0 of the pair on [0] (GSAm, GCAm; keeps the realisation)
result: keeps the realisation
registered as `source`
-/
#guard_msgs in #logic_pair_source ip

/-- A soundness failure from one candidate of a round (any result type): a valuation that is
coherent, well-typed, satisfies the candidate's decisions and atoms, and gives its value an
instance whose encoding is not an observation. -/
theorem not_sound_of_candidate {α β : Type} [NonDet α] [Normalize α] [Semantics α β] [Simulates α β]
    [TermTyping α β] [BranchTerm α β] {a : Ty} [Faithful β a] {S : TypingCtx} {e : Tm [] a}
    {P : Program α} {sch : ISchedule} {j : Nat} {σ : Valuation} {v : β} (hcoh : Coherent σ)
    (hwt : WellTypedValuation S σ)
    (hc : ∃ c ∈ (roundI S 0 sch P j).candidates, satB σ c.answer.branch.map = true ∧
      c.answer.branch.log.all (fun x => x.2.truth σ) = true ∧
      Semantics.sem σ c.answer.value = .value v)
    (hno : ¬ Obs e (Faithful.enc v)) : ¬ SourceSound S e scalarView P := by
  intro h
  obtain ⟨c, hm, hs, ha, hv⟩ := hc
  exact hno (h 0 sch j c hm σ v _
    ⟨hcoh, hwt, (satB_iff _ _).mp hs, fun x hx => List.all_eq_true.mp ha x hx⟩
    hv rfl)

/-- The valuation with `p = (1, 0)` and `q = (a, b)`. -/
def σpq (a b : Nat) : Valuation :=
  Valuation.ofRoots fun p =>
    if p = [0] then .app 0 [num 1, num 0] else if p = [1] then .app 0 [num a, num b] else num 0

/-- The data roots of `ip`'s context are the two pairs. -/
theorem ip_ctx_data {p : List Nat} {s : TypeCode} (h : ip.ctx p = some (.data s)) :
    (p = [0] ∨ p = [1]) ∧ s = .prod .nat .nat := by
  have hp : p = p.reverse.reverse := (List.reverse_reverse p).symm
  simp only [ip.ctx] at h
  generalize p.reverse = q at h hp
  subst hp
  match q, h with
  | [0], h => cases h; exact ⟨.inl rfl, rfl⟩
  | [1], h => cases h; exact ⟨.inr rfl, rfl⟩
  | [], h => cases h
  | 0 :: _ :: _, h => cases h
  | 1 :: _ :: _, h => cases h
  | (_ + 2) :: _, h => cases h

theorem σpq_wellTyped (a b : Nat) : WellTypedValuation ip.ctx (σpq a b) :=
  wellTyped_ofRootsT fun p s h => by
    obtain ⟨hp, rfl⟩ := ip_ctx_data h
    rcases hp with rfl | rfl
    · simp only [ite_eq_left, matchesTypeCode, Bool.and_eq_true]
      exact ⟨AtomPaired.matchesTypeCode_num 1, AtomPaired.matchesTypeCode_num 0⟩
    · simp only [ite_eq_right (show ([1] : List Nat) ≠ [0] by decide), ite_eq_left, matchesTypeCode,
        Bool.and_eq_true]
      exact ⟨AtomPaired.matchesTypeCode_num a, AtomPaired.matchesTypeCode_num b⟩

/-- **The off-diagonal represented result, from a computed round**: round 1 of the default
schedule has a candidate for which the valuation with `p = (1, 0)`, `q = (0, 0)` holds, and which
it gives the instance `((1, 0), (0, 0))`. -/
theorem ip_candidate : ∃ c ∈ (roundI ip.ctx 0 defaultSchedule ip.L 1).candidates,
    satB (σpq 0 0) c.answer.branch.map = true ∧
      c.answer.branch.log.all (fun x => x.2.truth (σpq 0 0)) = true ∧
      Semantics.sem (σpq 0 0) c.answer.value =
        .value ((Cleap.Std.N.L.ofVal 1, Cleap.Std.N.L.ofVal 0),
          (Cleap.Std.N.L.ofVal 0, Cleap.Std.N.L.ofVal 0)) := by
  decide +kernel

/-- Every observation of the diagonal query's term is on the diagonal: the meaning, through the
diagonal query's generated source theorem and `t3_diag`, whatever lemma an emitter fails at. -/
theorem t3_obs_diag (w : (N × N) × (N × N))
    (h : Obs (source% Cleap.Bridge.V11Tests.t3) (Faithful.enc w)) : w.1 = w.2 :=
  Cleap.Bridge.V11Tests.t3_diag w ((Cleap.Bridge.V11Tests.t3.sourceA w).mp h)

/-- **D1**: the mutant is not sound against the diagonal query's term. -/
theorem ip_unsound : ¬ SourceSound ip.ctx (source% Cleap.Bridge.V11Tests.t3) scalarView ip.L := by
  refine not_sound_of_candidate (Valuation.ofRoots_coherent _) (σpq_wellTyped 0 0) ip_candidate ?_
  intro h
  have hd := t3_obs_diag _ h
  simp only [Prod.mk.injEq] at hd
  have h1 := congrArg Cleap.Std.N.L.toVal hd.1
  rw [Cleap.Std.N.L.toVal_ofVal, Cleap.Std.N.L.toVal_ofVal] at h1
  cases h1

/--
error: logic: `Cleap.Bridge.V14Tests.ip.sourceA` does not state the capability `source` of `Cleap.Bridge.V11Tests.t3`: the statement is fixed, with the context `Cleap.Bridge.V11Tests.t3.ctx`, the term `source% Cleap.Bridge.V11Tests.t3` and the registered encoding (doc/TASK-S3.md, G1; step N2); expected
  SourceLevelA V11Tests.t3.ctx
    (Tm.free.let_
      (((Tm.var Source.Var.here).fst.let_
            (Tm.atom Source.Rel.le [(Int.negSucc 0, Source.Var.here)] (Int.ofNat 1))).guard
        ((Tm.var Source.Var.here).pair (Tm.var Source.Var.here))))
    Faithful.enc V11Tests.t3.L
A theorem about another term or encoding registers as `paired`; an equivalence with `source% Cleap.Bridge.V11Tests.t3` gives the fixed statement (`Cleap.Bridge.SourceLevel.of_obs_iff`).
differs in: the context, the reading, the program
the context, in the theorem's type:
  ip.ctx
and rebuilt here:
  V11Tests.t3.ctx
the reading, in the theorem's type:
  Tm.free.let_
    (Tm.free.let_
      (((Tm.var Source.Var.here.there).fst.let_
            (Tm.atom Source.Rel.le [(Int.negSucc 0, Source.Var.here)] (Int.ofNat 1))).guard
        ((Tm.var Source.Var.here.there).pair (Tm.var Source.Var.here))))
and rebuilt here:
  Tm.free.let_
    (((Tm.var Source.Var.here).fst.let_ (Tm.atom Source.Rel.le [(Int.negSucc 0, Source.Var.here)] (Int.ofNat 1))).guard
      ((Tm.var Source.Var.here).pair (Tm.var Source.Var.here)))
the program, in the theorem's type:
  ip.L
and rebuilt here:
  V11Tests.t3.L
-/
#guard_msgs in
attribute [logic_capability Cleap.Bridge.V11Tests.t3 source] ip.sourceA

/-! ## T2: atoms of several terms -/

/-- A repeated field. -/
@[logic] def r2 : N × N :=
  let p : N × N := free
  atom!(p.1 + p.1 ≤ 4) &> p

/-- Two different fields. -/
@[logic] def r3 : N × N :=
  let p : N × N := free
  atom!(p.1 ≤ p.2) &> p

/-- Opposite coefficients. -/
@[logic] def r4 : N × N :=
  let p : N × N := free
  atom!(p.1 ≤ p.1 + 4) &> p

/-- A zero coefficient. -/
@[logic] def r5 : N × N :=
  let p : N × N := free
  atom!(0 * p.1 ≤ 4) &> p

/--
info: Cleap.Bridge.V14Tests.r2.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.V14Tests.r2.guard_shape; realisation: binding 1: free, the pair hole on [0]
guard: an atom of 2 terms on fields 0, 0 of the pair on [0] (GSAm, GCAm; keeps the realisation)
result: keeps the realisation
registered as `source`
-/
#guard_msgs in #logic_pair_source r2
/--
info: #logic_derive_claims Cleap.Bridge.V14Tests.r2 at Cleap.Bridge.defaultSchedule:
  route: the registered joint source theorem `Cleap.Bridge.V14Tests.r2.sourceA` (`SourceLevelA`)
  Cleap.Bridge.V14Tests.r2.certified: added, registered as `certified`
  Cleap.Bridge.V14Tests.r2.sound: added, registered as `sound`
  Cleap.Bridge.V14Tests.r2.covered: added, registered as `covered`
  Cleap.Bridge.V14Tests.r2.covered: at `Cleap.Bridge.defaultSchedule` (closer: Linear.intervalCloser), from the schedule facts `Cleap.Bridge.defaultSchedule_resource` and `Cleap.Bridge.defaultSchedule_leaf`; it gives each observation a witnessed label and a representing valuation, not a displayed model (C7 of doc/TASK-B8.md)
  Cleap.Bridge.V14Tests.r2.correct: added
-/
#guard_msgs in #logic_derive_claims r2
/--
info: Cleap.Bridge.V14Tests.r3.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.V14Tests.r3.guard_shape; realisation: binding 1: free, the pair hole on [0]
guard: an atom of 2 terms on fields 0, 1 of the pair on [0] (GSAm, GCAm; keeps the realisation)
result: keeps the realisation
registered as `source`
-/
#guard_msgs in #logic_pair_source r3
/--
info: #logic_derive_claims Cleap.Bridge.V14Tests.r3 at Cleap.Bridge.defaultSchedule:
  route: the registered joint source theorem `Cleap.Bridge.V14Tests.r3.sourceA` (`SourceLevelA`)
  Cleap.Bridge.V14Tests.r3.certified: added, registered as `certified`
  Cleap.Bridge.V14Tests.r3.sound: added, registered as `sound`
  Cleap.Bridge.V14Tests.r3.covered: added, registered as `covered`
  Cleap.Bridge.V14Tests.r3.covered: at `Cleap.Bridge.defaultSchedule` (closer: Linear.intervalCloser), from the schedule facts `Cleap.Bridge.defaultSchedule_resource` and `Cleap.Bridge.defaultSchedule_leaf`; it gives each observation a witnessed label and a representing valuation, not a displayed model (C7 of doc/TASK-B8.md)
  Cleap.Bridge.V14Tests.r3.correct: added
-/
#guard_msgs in #logic_derive_claims r3
/--
info: Cleap.Bridge.V14Tests.r4.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.V14Tests.r4.guard_shape; realisation: binding 1: free, the pair hole on [0]
guard: an atom of 2 terms on fields 0, 0 of the pair on [0] (GSAm, GCAm; keeps the realisation)
result: keeps the realisation
registered as `source`
-/
#guard_msgs in #logic_pair_source r4
/--
info: #logic_derive_claims Cleap.Bridge.V14Tests.r4 at Cleap.Bridge.defaultSchedule:
  route: the registered joint source theorem `Cleap.Bridge.V14Tests.r4.sourceA` (`SourceLevelA`)
  Cleap.Bridge.V14Tests.r4.certified: added, registered as `certified`
  Cleap.Bridge.V14Tests.r4.sound: added, registered as `sound`
  Cleap.Bridge.V14Tests.r4.covered: added, registered as `covered`
  Cleap.Bridge.V14Tests.r4.covered: at `Cleap.Bridge.defaultSchedule` (closer: Linear.intervalCloser), from the schedule facts `Cleap.Bridge.defaultSchedule_resource` and `Cleap.Bridge.defaultSchedule_leaf`; it gives each observation a witnessed label and a representing valuation, not a displayed model (C7 of doc/TASK-B8.md)
  Cleap.Bridge.V14Tests.r4.correct: added
-/
#guard_msgs in #logic_derive_claims r4
/--
info: Cleap.Bridge.V14Tests.r5.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.V14Tests.r5.guard_shape; realisation: binding 1: free, the pair hole on [0]
guard: an atom on field 0 of the pair on [0] (GSAm, GCAm; keeps the realisation)
result: keeps the realisation
registered as `source`
-/
#guard_msgs in #logic_pair_source r5
/--
info: #logic_derive_claims Cleap.Bridge.V14Tests.r5 at Cleap.Bridge.defaultSchedule:
  route: the registered joint source theorem `Cleap.Bridge.V14Tests.r5.sourceA` (`SourceLevelA`)
  Cleap.Bridge.V14Tests.r5.certified: added, registered as `certified`
  Cleap.Bridge.V14Tests.r5.sound: added, registered as `sound`
  Cleap.Bridge.V14Tests.r5.covered: added, registered as `covered`
  Cleap.Bridge.V14Tests.r5.covered: at `Cleap.Bridge.defaultSchedule` (closer: Linear.intervalCloser), from the schedule facts `Cleap.Bridge.defaultSchedule_resource` and `Cleap.Bridge.defaultSchedule_leaf`; it gives each observation a witnessed label and a representing valuation, not a displayed model (C7 of doc/TASK-B8.md)
  Cleap.Bridge.V14Tests.r5.correct: added
-/
#guard_msgs in #logic_derive_claims r5

/-! ## T3: the source demand is kept -/

/-- `r4`'s lifted term posts both operands on the first field, `+1` and `-1`. -/
theorem r4_L (n : Nat) : r4.L n Supply.root =
    Prod.L.guard (.prog [1])
      (.atom ⟨[(.arg 0 (.prog [0]), 1), (.arg 0 (.prog [0]), -1)], -4, .le⟩)
      (NonDet.hole (.prog [0])) := by
  cases n <;> rfl

/-- `r5`'s lifted term posts the zero-coefficient operand. -/
theorem r5_L (n : Nat) : r5.L n Supply.root =
    Prod.L.guard (.prog [1]) (.atom ⟨[(.arg 0 (.prog [0]), 0)], -4, .le⟩)
      (NonDet.hole (.prog [0])) := by
  cases n <;> rfl

/-- The reader's terms keep the operands too. -/
example : source% r4 =
    .let_ .free (.guard (.let_ (.fst (.var .here)) (.atom .le [(1, .here), (-1, .here)] (-4)))
      (.var .here)) := rfl
example : source% r5 =
    .let_ .free (.guard (.let_ (.fst (.var .here)) (.atom .le [(0, .here)] (-4))) (.var .here)) := rfl

/-- The mutant emitter that drops cancelled operands fails (the recorded run). -/
@[logic] def r4m : N × N :=
  let p : N × N := free
  atom!(p.1 ≤ p.1 + 4) &> p

@[logic] def r5m : N × N :=
  let p : N × N := free
  atom!(0 * p.1 ≤ 4) &> p

/--
error: #logic_pair_source: the posted atom's terms are not the source operands in order (none merged or dropped, R3):
  []
-/
#guard_msgs in
set_option logic.pairSource.mutantDropCancelled true in
#logic_pair_source r4m

/--
error: #logic_pair_source: the posted atom's terms are not the source operands in order (none merged or dropped, R3):
  []
-/
#guard_msgs in
set_option logic.pairSource.mutantDropCancelled true in
#logic_pair_source r5m

/-! ## R7: still refused, each pinned

The alias queries stay pinned in `Cleap.Bridge.V11Tests` (`m6`, `m7`, `m8`). -/

/-- A pair of pairs on one root. -/
@[logic] def k1 : (N × N) × N :=
  let p : (N × N) × N := free
  atom!(1 ≤ p.2) &> p

/--
error: #logic_pair_source: a pair variable that is not a pair of numbers (the joint route reads `nat × nat`)
-/
#guard_msgs in #logic_pair_source k1

/-- A private unknown beside the guard, served since step G17.2. -/
@[logic] def k2 : N × N :=
  let p : N × N := free
  atom!(1 ≤ p.1) &> (let z : N × N := free; z)

/--
info: Cleap.Bridge.V14Tests.k2.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.V14Tests.k2.guard_shape; realisation: binding 1: free, the pair hole on [0]
guard: an atom on field 0 of the pair on [0] (GSAm, GCAm; keeps the realisation)
unknown: on [2], bound behind guard 1; fresh there, and read by no guard in front (step G17.2)
result: keeps the roots in scope in front of the guards (RCX; step G17.2)
registered as `source`
-/
#guard_msgs in #logic_pair_source k2

/-- An atom on fields of two pairs (outside R2's one pair per atom; recorded in REPORT-V14). -/
@[logic] def k3 : N × N :=
  let p : N × N := free
  let q : N × N := free
  atom!(p.1 ≤ q.1) &> p

/--
error: #logic_pair_source: an atom on fields of two pairs (the joint route reads one pair per atom)
-/
#guard_msgs in #logic_pair_source k3

/-! ## T4: a field without arithmetic -/

/--
error: logic: `atom!` operand at type `Bool` needs a Peano-shaped type connected to the runtime
-/
#guard_msgs in
@[logic] def b1 : Bool × N :=
  let p : Bool × N := free
  atom!(1 ≤ p.1) &> p

/--
error: #logic_pair_source: an atom on field 0 of the pair on [0], whose type `Cleap.Bridge.Bit.L` has holes that realise every value but no law for the atom's reading (no `Cleap.Bridge.PairEnvAtom.AtomField` instance)
-/
#guard_msgs in
run_elab Cleap.Meta.PairEnvEmit.requireAtomField ``Cleap.Bridge.Bit.L 0 [0]

end Cleap.Bridge.V14Tests

/-! ## Axioms (pinned) -/

/--
info: 'Cleap.Bridge.V14Tests.ip_unsound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms Cleap.Bridge.V14Tests.ip_unsound
/--
info: 'Cleap.Bridge.V14Tests.r3.correct' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms Cleap.Bridge.V14Tests.r3.correct
/--
info: 'Cleap.Bridge.PairEnvAtomMixed.atom_readerM' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms Cleap.Bridge.PairEnvAtomMixed.atom_readerM
/--
info: 'Cleap.Bridge.PairEnvAtom.GSAs' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms Cleap.Bridge.PairEnvAtom.GSAs
/--
info: 'Cleap.Bridge.PairEnvAtom.GCAs' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms Cleap.Bridge.PairEnvAtom.GCAs
