import Cleap.Bridge.G4Tutorial
import Cleap.Bridge.NegReply
import Audit.Registration
import Cleap.Bridge.E8Rollback
-- These tests pin the long reports (step U1.3: the short mode is the default).
set_option cleap.messages.long true

/-!
# Cleap.Bridge.G4Query: the milestone, a public pair with a positive and a negative request (step G4; T1–T4, T6)

doc/TASK-G4.md. The query is the tutorial's (`Cleap/Bridge/G4Tutorial.lean`):
`qa := let p : N × N := free; atom!(1 ≤ p.1) &> p`, with `p` the public input. The tutorial asks
the commands; this module proves facts about the user's graph from the source semantics, the mutant
and the negative side, by hand (M10).

* **T1 (G4.0).** What still refuses: a pair input next to a number input, an unused pair binding
  (the mutant), and the graph requests before the graph.
* **M3, readable** (`qa.graph_iff`, generated since step U1; the hand proof is kept as
  `qa.graph_iff_hand`, a reference): at input `(k, j)` the graph holds exactly for `(k, j)` when
  `k ≥ 1`. With the generated `qa.soundAt`/`qa.coversAt`: every represented result is the input and
  its first field is at least 1 (`sound_readable`); for `k ≥ 1` the input is covered at a valuation
  whose public pair is the input (`covers_readable`).
* **M4 (C3).** The closed claims from the graph equal V11's in statement (`rfl` between types) and
  do not depend on the registered source theorem `qa.sourceA` (checked on the declarations).
* **T3 (C4, M5).** The mutant `qaM` returns a separately allocated pair under the same constraint. It
  meets `qa`'s closed claims (a hand joint source theorem at root `[1]`), and `qa`'s public theorem
  refuses it: round 1 of the default schedule has the candidate `(3, 5)` at a valuation whose public
  pair is `(2, 7)`.
* **C5 (M6).** At `(2, 7)`, `(2, 7)` is present and `(2, 8)` excluded though it satisfies the guard.
* **C6 (M7).** At `(0, 7)`, absence, from NEG4's rule named `guardProjAtom` by the checker.
* **C7 (M8).** The open specification (no rule for a wrong second field): its run is negatively
  sound and covers its rules; refutation completeness is false; `(2, 8)` at `(2, 7)` is a direct
  refutation of the graph and not a certified negative answer.
* **T4 (M9).** Three replies of three kinds: excluded at `(2, 7)` for `(2, 8)`, certified at
  `(0, 7)` with its rule, unanswered at an input cut by the budget.
* **T6.** V11's, G2's and NEG3's tests are unchanged by this step.
-/

open Cleap.Tests (N)
open Cleap.Std.N
open KicsLean (Valuation Supply)
open KicsLean.NegProjection (Interface Public)
open KicsLean.Complement
open Cleap.Source (Val Total Derives Le Env Tm linVal)
open Cleap.Bridge.Graph (selGraph CandRep LateRep Dom iface pairAt)
open Cleap.Bridge.PairEnvKit (Real)
open Cleap.Bridge.NEG4Absence (AbsRule AbsName absRule? absRule?_sound fstVal)
open Cleap.Bridge.NegReply (NegReply RuleSet Unanswered absRunE srcSpecE absent_of_rule)

namespace Cleap.Bridge.G4Query

open Cleap.Bridge.G4Tutorial

noncomputable section

/-! ## T1 (G4.0): what still refuses -/

/-- A pair input next to a number input. -/
@[logic] def mixed : N × N := let p : N × N := free; let x : N := free; atom!(x ≤ p.1) &> p

/--
error: #logic_graph: the public binder(s) [p] have pair type: step G4 reads one public pair, the query's first leading unknown and its only public binder (several named inputs with a pair among them are G4.6, not done)
-/
#guard_msgs in
#logic_graph mixed public p x

set_option linter.unusedVariables false in
/-- **The mutant** (M5): a separately allocated pair under the same constraint; `p` is never read. -/
@[logic] def qaM : N × N := let p : N × N := free; let q : N × N := free; atom!(1 ≤ q.1) &> q

/--
error: #logic_pair_source: the shared binding 1 is `free` and unused: no hole realises it
-/
#guard_msgs in
#logic_pair_source qaM

/--
error: #logic_graph_sound: missing [Cleap.Bridge.G4Query.mixed.pubs,
 Cleap.Bridge.G4Query.mixed.sel,
 Cleap.Bridge.G4Query.mixed.body,
 Cleap.Bridge.G4Query.mixed.opened,
 Cleap.Bridge.G4Query.mixed.graph,
 Cleap.Bridge.G4Query.mixed.pubsTyped,
 Cleap.Bridge.G4Query.mixed.pubsNodup]: run `#logic_graph Cleap.Bridge.G4Query.mixed public x` first
-/
#guard_msgs in
#logic_graph_sound mixed

/-! ## Criterion 2: registration fixtures for the pair route

The pair route's elaborators live in `Cleap.Bridge.GraphGenPair`, outside the library's generator
modules, so the registration fixtures of `Cleap/Bridge/E5Registration.lean` do not enumerate them
(as for `#logic_pair_source`, whose fixture is in `Cleap/Bridge/B8Client.lean`). Each request is
checked here: everything it adds is recorded.

Step E9.2 (doc/TASK-E9.md W1, W2, T2): before each registration fixture (which is also the retry
under the same names), the rollback checks of the same request: a kernel failure injected after the
generator's own work (step E8), after its first declaration (`at "decl"`) and, for the graph request,
which emits two bundles (`q.env`, `q.graph`), after the first bundle (`at "bundle"`). Each leaves no
declaration, no recovery axiom and no extension entry, and the retry adds the request's declarations. -/

/-- The query of the pair route's fixtures: one public pair, read by the joint readers. -/
@[logic] def qp : N × N := let p : N × N := free; atom!(2 ≤ p.1) &> p

/--
info: rollback: command `Cleap.Meta.PairEnvEmit.elabLogicPairSource`: the injected kernel failure after its first declaration left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 2 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Meta.PairEnvEmit.elabLogicPairSource at "decl" in
#logic_pair_source qp

#logic_pair_source qp

/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraphPair`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 9 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraphPair in
#logic_graph qp public p

/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraphPair`: the injected kernel failure after its first declaration left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 9 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraphPair at "decl" in
#logic_graph qp public p

/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraphPair`: the injected kernel failure after its first bundle left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 9 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraphPair at "bundle" in
#logic_graph qp public p

/--
info: #logic_graph Cleap.Bridge.G4Query.qp: 1 public binder, a pair (step G4; the joint route):
  p: leading unknown 0, root [0], read by the pair hole (`Cleap.Bridge.Graph.pairAt`)
private leading unknowns: []
readers: the joint readers of `#logic_pair_source`, keyed by `Cleap.Bridge.G4Query.qp.guard_shape`; the environment reads only the public root (`Cleap.Bridge.G4Query.qp.envReads`)
qp.graph_iff: at the input (k, j), the result v is in the graph exactly when 2 ≤ k ∧ v = Val.pair (Val.ofNat k) (Val.ofNat j)
added: [Cleap.Bridge.G4Query.qp.sel,
 Cleap.Bridge.G4Query.qp.body,
 Cleap.Bridge.G4Query.qp.opened,
 Cleap.Bridge.G4Query.qp.pub,
 Cleap.Bridge.G4Query.qp.env,
 Cleap.Bridge.G4Query.qp.envReads,
 Cleap.Bridge.G4Query.qp.graph,
 Cleap.Bridge.G4Query.qp.pubTyped,
 Cleap.Bridge.G4Query.qp.graph_iff]
---
info: registration: command `Cleap.Bridge.GraphGenPair.elabLogicGraphPair`: recorded 9, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.G4Query.qp.body (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.G4Query.qp.env (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.G4Query.qp.envReads (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.G4Query.qp.graph (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.G4Query.qp.graph_iff (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.G4Query.qp.opened (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.G4Query.qp.pub (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.G4Query.qp.pubTyped (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.G4Query.qp.sel (Cleap.Meta.generatedExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.GraphGenPair.elabLogicGraphPair in
#logic_graph qp public p

/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraphSoundPair`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 4 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraphSoundPair in
#logic_graph_sound qp

/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraphSoundPair`: the injected kernel failure after its first declaration left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 4 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraphSoundPair at "decl" in
#logic_graph_sound qp

/--
info: #logic_graph_sound Cleap.Bridge.G4Query.qp: a public pair at [0]; one application of `Cleap.Bridge.Graph.graphSound_of_readers` to the joint readers
Cleap.Bridge.G4Query.qp.soundOfGraph: the closed source soundness, by hiding the input (`sourceSound_of_graphSound_real`)
added: [Cleap.Bridge.G4Query.qp.graphSound,
 Cleap.Bridge.G4Query.qp.soundAt,
 Cleap.Bridge.G4Query.qp.soundOfGraph,
 Cleap.Bridge.G4Query.qp.soundAtRead]
---
info: registration: command `Cleap.Bridge.GraphGenPair.elabLogicGraphSoundPair`: recorded 4, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.G4Query.qp.graphSound (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.G4Query.qp.soundAt (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.G4Query.qp.soundAtRead (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.G4Query.qp.soundOfGraph (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.GraphGenPair.elabLogicGraphSoundPair in
#logic_graph_sound qp

/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraphCoversPair`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 4 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraphCoversPair in
#logic_graph_covers qp

/--
info: rollback: command `Cleap.Bridge.GraphGenPair.elabLogicGraphCoversPair`: the injected kernel failure after its first declaration left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 4 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphGenPair.elabLogicGraphCoversPair at "decl" in
#logic_graph_covers qp

/--
info: #logic_graph_covers Cleap.Bridge.G4Query.qp at Cleap.Bridge.defaultSchedule: a public pair at [0]; one application of `Cleap.Bridge.Graph.graphCovers_of_readers` to the joint readers, which keep the valuation (`Keeps`, M1), from the schedule facts `Cleap.Bridge.defaultSchedule_resource` and `Cleap.Bridge.defaultSchedule_leaf`
Cleap.Bridge.G4Query.qp.coveredOfGraph: the closed coverage, by hiding the input (`covered_of_graphCovers_real`)
added: [Cleap.Bridge.G4Query.qp.graphCovers,
 Cleap.Bridge.G4Query.qp.coversAt,
 Cleap.Bridge.G4Query.qp.coveredOfGraph,
 Cleap.Bridge.G4Query.qp.coversAtRead]
---
info: registration: command `Cleap.Bridge.GraphGenPair.elabLogicGraphCoversPair`: recorded 4, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.G4Query.qp.coveredOfGraph (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.G4Query.qp.coversAt (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.G4Query.qp.coversAtRead (Cleap.Meta.generatedProofExt)
  recorded Cleap.Bridge.G4Query.qp.graphCovers (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.GraphGenPair.elabLogicGraphCoversPair in
#logic_graph_covers qp

/-! ## M3, readable -/

theorem int_le_iff (k : Nat) : decide ((-1 : Int) * (k : Int) + 0 + 1 ≤ 0) = true ↔ 1 ≤ k := by
  rw [decide_eq_true_iff, Int.add_zero, Int.neg_one_mul, Int.add_comm, ← Int.sub_eq_add_neg]
  exact ⟨fun h => Int.ofNat_le.mp (Int.le_of_sub_nonpos h),
    fun h => Int.sub_nonpos_of_le (Int.ofNat_le.mpr h)⟩

/-- **The user's graph at `(k, j)`, by hand** (M3): exactly `(k, j)`, when `k ≥ 1`. Kept as a
reference only (step U1, T4): the generator now emits `qa.graph_iff` (U1.4), whose statement is this
one (`graph_iff_generated` below); the uses below are of the generated theorem. -/
theorem qa.graph_iff_hand (k j : Nat) (v : Val (.pair .nat .nat)) :
    selGraph qa.sel qa.body (.pair (.ofNat k) (.ofNat j), ()) v ↔
      1 ≤ k ∧ v = .pair (.ofNat k) (.ofNat j) := by
  constructor
  · rintro ⟨ht, hd⟩
    rcases Derives.guard_iff.mp hd with rfl | ⟨hc, he⟩
    · exact absurd rfl ht.ne_bot
    obtain ⟨u, hu, ha⟩ := Derives.let_iff.mp hc
    obtain ⟨s, hs, hr⟩ := Derives.atom_one_iff.mp ha
    refine ⟨?_, ht.le_eq (Derives.var_iff.mp he)⟩
    simp only [linVal, Env.get] at hs
    split at hs
    · rename_i n s' hn hs'
      cases hs'; cases hs
      rcases Derives.fst_iff.mp hu with rfl | hp
      · cases hn
      · have hle : Val.pair u .bot ⊑ Val.pair (Val.ofNat k) (Val.ofNat j) := Derives.var_iff.mp hp
        cases hle with
        | pair h₁ _ =>
          have := (Cleap.Source.Val.num?_le hn h₁).symm.trans (Cleap.Source.Checked.num_ofNat k)
          cases this
          exact (int_le_iff k).mp hr
    · cases hs
  · rintro ⟨hk, rfl⟩
    refine ⟨.pair (Total.ofNat k) (Total.ofNat j), .guard ?_ (.var (Le.refl _))⟩
    refine .let_ (.fst (.var (.pair (Le.refl _) .bot)))
      (Derives.atom_one_iff.mpr ⟨_, ?_, (int_le_iff k).mpr hk⟩)
    simp only [linVal, Env.get, Cleap.Source.Checked.num_ofNat]; rfl

/-- **U1 G1**: the generated `qa.graph_iff` states the hand theorem, verbatim (`rfl` between the
types). -/
theorem graph_iff_generated : type_of% @qa.graph_iff = type_of% @qa.graph_iff_hand := rfl

/-- **U1 G2**: the generated read claims are the hand ones below, in statement. -/
example : type_of% @qa.soundAtRead = ∀ (k j : Nat) (σ : Valuation) (v : Val (.pair .nat .nat)),
    pairAt σ qa.pub = .pair (.ofNat k) (.ofNat j) →
    CandRep qa.ctx qa.L Cleap.Bridge.scalarView σ v → 1 ≤ k ∧ v = .pair (.ofNat k) (.ofNat j) := rfl

/-- **M3, soundness, as read**: at a valuation whose public pair is `(k, j)`, every represented
result is `(k, j)`, and `k ≥ 1`. -/
theorem sound_readable (k j : Nat) (σ : Valuation) (v : Val (.pair .nat .nat))
    (hp : pairAt σ qa.pub = .pair (.ofNat k) (.ofNat j))
    (hr : CandRep qa.ctx qa.L Cleap.Bridge.scalarView σ v) :
    1 ≤ k ∧ v = .pair (.ofNat k) (.ofNat j) :=
  (qa.graph_iff k j v).mp (qa.soundAt k j σ v hp hr)

/-- **M3, coverage, as read**: for `k ≥ 1`, `(k, j)` is represented late at a valuation of the
domain whose public pair is `(k, j)`. -/
theorem covers_readable (k j : Nat) (hk : 1 ≤ k) :
    ∃ σ, Dom qa.ctx (iface qa.pub) σ ∧ pairAt σ qa.pub = .pair (.ofNat k) (.ofNat j) ∧
      LateRep qa.ctx Cleap.Bridge.defaultSchedule qa.L Cleap.Bridge.scalarView σ
        (.pair (.ofNat k) (.ofNat j)) :=
  qa.coversAt k j _ ((qa.graph_iff k j _).mpr ⟨hk, rfl⟩)

/-! ## M4 (C3): the closed claims from the graph, V11's statements, not from `qa.sourceA` -/

example : type_of% @qa.soundOfGraph = type_of% @qa.sound := rfl
example : type_of% @qa.coveredOfGraph = type_of% @qa.covered := rfl

open Lean in
/-- Whether the value or type of `d` reaches `target` through declarations under the prefix `pre`,
transitively (a search with fuel; running out is an error, not an answer). -/
def reaches (d target pre : Name) (fuel : Nat := 10000) : MetaM Bool := do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut todo : List Name := [d]
  for _ in [0:fuel] do
    match todo with
    | [] => return false
    | n :: rest =>
      todo := rest
      if n == target then return true
      if seen.contains n then continue
      seen := seen.insert n
      let some ci := env.find? n | continue
      let used := (ci.value?.map (·.getUsedConstants) |>.getD #[]) ++ ci.type.getUsedConstants
      for c in used do
        if pre.isPrefixOf c then todo := c :: todo
  throwError "reaches: out of fuel"

/--
info: false
-/
#guard_msgs in #eval reaches ``Cleap.Bridge.G4Tutorial.qa.soundOfGraph ``Cleap.Bridge.G4Tutorial.qa.sourceA `Cleap.Bridge.G4Tutorial.qa
/--
info: false
-/
#guard_msgs in #eval reaches ``Cleap.Bridge.G4Tutorial.qa.coveredOfGraph ``Cleap.Bridge.G4Tutorial.qa.sourceA `Cleap.Bridge.G4Tutorial.qa
/--
info: true
-/
#guard_msgs in #eval reaches ``Cleap.Bridge.G4Tutorial.qa.soundOfGraph ``Cleap.Bridge.G4Tutorial.qa.graphSound `Cleap.Bridge.G4Tutorial.qa
/--
info: true
-/
#guard_msgs in #eval reaches ``Cleap.Bridge.G4Tutorial.qa.coveredOfGraph ``Cleap.Bridge.G4Tutorial.qa.graphCovers `Cleap.Bridge.G4Tutorial.qa
-- The positive control: V11's claims are derived from the registered source theorem.
/--
info: true
-/
#guard_msgs in #eval reaches ``Cleap.Bridge.G4Tutorial.qa.sound ``Cleap.Bridge.G4Tutorial.qa.sourceA `Cleap.Bridge.G4Tutorial.qa

/-! ## T3 (C4, M5): the mutant -/

/-- The mutant's program, unfolded: the guard on the first field of the second hole. -/
theorem qaM.guard_shape : ∀ (n : Nat),
    qaM.L n Supply.root =
      Prod.L.guard (Supply.site 2 Supply.root).id
        (KicsLean.Constraint.atom
          { terms := [] ++ [(KicsLean.ID.arg 0 (Supply.idAt 1 Supply.root), -1)], const := 1,
            rel := KicsLean.LinRel.le })
        (KicsLean.ensure.G (KicsLean.NonDet.hole (Supply.idAt 1 Supply.root)) KicsLean.cutK
          (Bool.L.ofRef KicsLean.Bool.L.true).toRef) := by
  intro n; cases n <;> rfl

/-- The pair type of the runtime. -/
abbrev PNN := Prod.L Cleap.Std.N.L Cleap.Std.N.L

open Cleap.Bridge in
/-- **The mutant meets `qa`'s closed source theorem** (by hand: the joint rule with the one binding
realised at root `[1]`, the mutant's second hole). -/
theorem qaM.sourceA_qa : SourceLevelA qaM.ctx (source% qa) Faithful.enc qaM.L :=
  PairEnvJoint.SourceLevelA.env_rule2 (PairEnv.Binds.nil.snoc Cleap.Source.Tm.free)
    ((Cleap.Source.Tm.var .here).fst.let_ (Cleap.Source.Tm.atom .le [(Int.negSucc 0, .here)] 1))
    (Cleap.Source.Tm.var .here) (fun _ => (Real.nil.free (α := PNN) [1]).env)
    (fun _ σ => KicsLean.LinAtom.truth σ
      (PairEnvAtom.postedAtom [1] PairEnvAtom.Proj.fst (Int.negSucc 0) 1 .le) = true)
    (fun _ σ w => KicsLean.Instance σ (Prod.L.hole (KicsLean.ID.prog [1])) w)
    (fun n σ w _ => by
      show KicsLean.JointSem.semA σ (qaM.L n Supply.root) = _ ↔ _
      rw [qaM.guard_shape n]
      exact PairEnvAtom.guard_atom_value σ _ _ (KicsLean.BranchTerm.noAtom_hole (Supply.idAt 1 Supply.root)) w)
    (PairEnvKit.hbs_of _)
    (fun ρ _ hb _ _ => PairEnvKit.hbc_of _ (by decide) (by decide) ρ hb)
    (fun _ σ hσ ht => PairEnvAtom.GSA hσ (by decide) rfl PairEnvAtom.Proj.fst (Int.negSucc 0) 1 .le ht)
    (fun _ σ w hσ i => PairEnvKit.FS.var (fun _ => rfl) σ w hσ i)
    (PairEnvJoint.Completes.of_keep
      (fun _ σ hσ d => PairEnvAtom.GCA hσ (by decide) rfl PairEnvAtom.Proj.fst (Int.negSucc 0) 1 .le d)
      fun _ σ w hσ d => PairEnvKit.FC.var (fun _ => rfl) σ w hσ d)

open Cleap.Bridge in
/-- **T3, through the closed claims, accepted**: `qa`'s closed soundness holds for the mutant. -/
theorem qaM.closed_sound : SourceSound qaM.ctx (source% qa) scalarView qaM.L :=
  SourceSound.of_sourceLevelA qaM.good qaM.typed qaM.sourceA_qa

open Cleap.Bridge in
/-- **T3, through the closed claims, accepted**: `qa`'s closed coverage holds for the mutant. -/
theorem qaM.closed_covered : Covered qaM.ctx defaultSchedule (source% qa) scalarView qaM.L :=
  Covered.of_sourceLevelA defaultSchedule defaultSchedule_resource defaultSchedule_leaf qaM.R
    qaM.good qaM.typed qaM.keyCons qaM.legal qaM.bbranching qaM.sourceA_qa

/-- The mutant's two roots realised at `[0]` and `[1]`. -/
def RM : Real ((Cleap.Bridge.PairEnv.Binds.nil.snoc
    (Cleap.Source.Tm.free : Cleap.Source.Tm [] (.pair .nat .nat))).snoc
    (Cleap.Source.Tm.free : Cleap.Source.Tm [.pair .nat .nat] (.pair .nat .nat))) :=
  (Real.nil.free (α := PNN) [0]).free (α := PNN) [1]

/-- **The off-diagonal valuation**: the public pair `[0]` is `(2, 7)`, the mutant's pair `[1]` is
`(3, 5)`. -/
def σM : Valuation :=
  Valuation.ofRoots (RM.asg (.cons (.pair (.ofNat 3) (.ofNat 5)) (.cons (.pair (.ofNat 2) (.ofNat 7)) .nil))
    (Cleap.Bridge.PairEnvKit.base qaM.ctx))

theorem σM_ok : Cleap.Bridge.PairFrame.OK qaM.ctx σM :=
  Cleap.Bridge.PairEnvKit.ok_ofRoots
    (RM.asg_typed (by decide) _ (Cleap.Bridge.PairEnvKit.rootsTyped_base _))

theorem σM_pub : pairAt σM qa.pub = .pair (.ofNat 2) (.ofNat 7) := by decide +kernel

/-- A candidate of a computed round, checked at `σ`: its decisions and logged atoms hold there, and
its value reads `v`. -/
theorem candRep_of_check {S : KicsLean.TypingCtx} {P : KicsLean.Program PNN} {slice j : Nat}
    {sch : KicsLean.ISchedule} {σ : Valuation} {v : Val (.pair .nat .nat)}
    (hσ : Cleap.Bridge.PairFrame.OK S σ)
    (h : ((KicsLean.roundI S slice sch P j).candidates.any fun c =>
      KicsLean.satB σ c.answer.branch.map && c.answer.branch.log.all (fun e => e.2.truth σ) &&
        match KicsLean.Semantics.sem σ c.answer.value with
        | .value (b : N × N) => decide (Cleap.Bridge.Faithful.enc b = v)
        | _ => false) = true) :
    CandRep S P Cleap.Bridge.scalarView σ v := by
  obtain ⟨c, hc, hb⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true] at hb
  obtain ⟨⟨hD, hA⟩, hv⟩ := hb
  split at hv
  · rename_i b hs
    exact ⟨slice, sch, j, c, b, hc, ⟨hσ.1, hσ.2, (KicsLean.satB_iff σ _).mp hD,
      fun e he => List.all_eq_true.mp hA e he⟩, hs, congrArg some (of_decide_eq_true hv)⟩
  · cases hv

/-- Round 1 of the default schedule represents `(3, 5)` at `σM`. -/
theorem qaM_candRep : CandRep qaM.ctx qaM.L Cleap.Bridge.scalarView σM (.pair (.ofNat 3) (.ofNat 5)) :=
  candRep_of_check (slice := 0) (sch := Cleap.Bridge.defaultSchedule) (j := 1) σM_ok (by decide +kernel)

/-- **C4 (M5).** `qa`'s public theorem refuses the mutant's program: a candidate `(3, 5)` at a
valuation whose public pair is `(2, 7)`. -/
theorem qaM_refused : ¬ KicsLean.Graph.GraphSound qa.graph
    (CandRep qaM.ctx qaM.L Cleap.Bridge.scalarView) := by
  intro h
  have hg : selGraph qa.sel qa.body (pairAt σM qa.pub, ()) _ :=
    h σM σM _ (Interface.Agree.refl _ _) qaM_candRep
  rw [σM_pub, qa.graph_iff] at hg
  exact absurd hg.2 (by decide)

/-! ## Canonical valuations at a public pair -/

/-- The public pair realised at `[0]`. -/
def R0 : Real (Cleap.Bridge.PairEnv.Binds.nil.snoc (Cleap.Source.Tm.free : Cleap.Source.Tm [] (.pair .nat .nat))) :=
  Real.nil.free (α := PNN) [0]

/-- The canonical valuation whose public pair is `(k, j)`. -/
def at_ (k j : Nat) : Valuation :=
  Valuation.ofRoots (R0.asg (.cons (.pair (.ofNat k) (.ofNat j)) .nil) (Cleap.Bridge.PairEnvKit.base qa.ctx))

theorem dom_at (k j : Nat) : Dom qa.ctx (iface qa.pub) (at_ k j) :=
  ⟨Cleap.Bridge.PairEnvKit.ok_ofRoots (R0.asg_typed (by decide) _ (Cleap.Bridge.PairEnvKit.rootsTyped_base _)),
    Cleap.Bridge.Graph.canonOn_ofRoots _ _⟩

theorem pub_27 : pairAt (at_ 2 7) qa.pub = .pair (.ofNat 2) (.ofNat 7) := by decide +kernel
theorem pub_07 : pairAt (at_ 0 7) qa.pub = .pair (.ofNat 0) (.ofNat 7) := by decide +kernel

/-- The environment of the query is the public pair. -/
theorem qa.env_eq (σ : Valuation) : qa.env 0 σ = .cons (pairAt σ qa.pub) .nil := rfl

/-! ## C5 (M6): an excluded output that satisfies the guard -/

/-- The guard, read as a predicate on outputs: a pair of numbers whose first field is at least 1. -/
def GuardOK (v : Val (.pair .nat .nat)) : Prop :=
  ∃ k j, 1 ≤ k ∧ v = .pair (.ofNat k) (.ofNat j)

/-- **C5 (M6).** At `(2, 7)`: `(2, 7)` is present, `(2, 8)` is excluded, and `(2, 8)` satisfies the
guard. So the complement of the guard is not the complement of the graph. -/
theorem c5 :
    selGraph qa.sel qa.body (.pair (.ofNat 2) (.ofNat 7), ()) (.pair (.ofNat 2) (.ofNat 7)) ∧
    ¬ selGraph qa.sel qa.body (.pair (.ofNat 2) (.ofNat 7), ()) (.pair (.ofNat 2) (.ofNat 8)) ∧
    GuardOK (.pair (.ofNat 2) (.ofNat 8)) ∧
    ¬ ∀ v, Total v → (¬ selGraph qa.sel qa.body (.pair (.ofNat 2) (.ofNat 7), ()) v ↔ ¬ GuardOK v) := by
  have hin := (qa.graph_iff 2 7 (.pair (.ofNat 2) (.ofNat 7))).mpr ⟨by decide, rfl⟩
  have hout : ¬ selGraph qa.sel qa.body (.pair (.ofNat 2) (.ofNat 7), ()) (.pair (.ofNat 2) (.ofNat 8)) :=
    fun h => absurd ((qa.graph_iff 2 7 _).mp h).2 (by decide)
  have hg : GuardOK (.pair (.ofNat 2) (.ofNat 8)) := ⟨2, 8, by decide, rfl⟩
  exact ⟨hin, hout, hg, fun h =>
    (h _ (.pair (Total.ofNat 2) (Total.ofNat 8))).mp hout hg⟩

/-! ## C6 (M7): absence at `(0, 7)`, by a named rule -/

/-- The domain and interface of the query's specifications. -/
abbrev A := Dom qa.ctx (iface qa.pub)
abbrev X := iface qa.pub

/-- **C6 (M7).** At `(0, 7)` the checker names NEG4's rule `guardProjAtom`, and the user's graph is
empty there. -/
theorem c6 :
    absRule? (.cons (.pair (.ofNat 0) (.ofNat 7)) .nil) qa.body = some .guardProjAtom ∧
    ∀ v, ¬ selGraph qa.sel qa.body (.pair (.ofNat 0) (.ofNat 7), ()) v := by
  have hr : absRule? (.cons (.pair (.ofNat 0) (.ofNat 7)) .nil) qa.body = some .guardProjAtom := rfl
  exact ⟨hr, fun v ⟨hv, hd⟩ => Cleap.Bridge.NEG4Absence.absRule?_excl hr hv hd⟩

/-- **C6, through the absence request**: at every public valuation whose pair is `(0, 7)`, the
absence request answers (by its rule, which the checker names `guardProjAtom`), and every
observation of the source graph is excluded. -/
theorem c6_request {ρ : Valuation} (hρ : Public A X ρ)
    (hp : pairAt ρ qa.pub = .pair (.ofNat 0) (.ofNat 7)) :
    absRule? (qa.env 0 ρ) qa.body = some .guardProjAtom ∧
    (absRunE A X qa.env qa.envReads qa.body).rel () ρ ∧ Absent (srcSpecE A X qa.env qa.envReads qa.body) ρ := by
  have h : absRule? (qa.env 0 ρ) qa.body = some .guardProjAtom := by
    rw [qa.env_eq, hp]; exact c6.1
  exact ⟨h, absent_of_rule hρ h⟩

/-- `c6_request` applies: `(0, 7)` is an input of the domain. -/
example : Public A X (at_ 0 7) := KicsLean.NegProjection.public_of_mem X (dom_at 0 7)

/-! ## C7 (M8): an open rule set -/

/-- The rules of the open specification: the guard fails; the first field is wrong. There is no
rule for a wrong second field. -/
inductive M8Rule where
  | guardFails
  | wrongFirst

/-- The first field of the input, read off the environment. -/
def inFst (ρ : Valuation) : Val .nat := fstVal ((qa.env 0 ρ).get .here)

/-- The declared negative evidence of the open specification. -/
def negM8 (ρ : Valuation) (v : Val (.pair .nat .nat)) : Prop :=
  AbsRule (qa.env 0 ρ) qa.body ∨ fstVal v ≠ inFst ρ

theorem negM8_invariant (v : Val (.pair .nat .nat)) : X.Invariant (negM8 · v) := by
  intro σ τ hag h
  show AbsRule (qa.env 0 τ) qa.body ∨ fstVal v ≠ fstVal ((qa.env 0 τ).get .here)
  rw [← qa.envReads 0 0 σ τ hag]
  exact h

/-- At an input, the graph's values are the input. -/
theorem graph_eq {ρ : Valuation} {v : Val (.pair .nat .nat)} (hv : Total v)
    (h : qa.graph.graph ρ v) : v = (qa.env 0 ρ).get .here := by
  obtain ⟨_, hd⟩ := h
  rcases Derives.guard_iff.mp hd with rfl | ⟨_, he⟩
  · exact absurd rfl hv.ne_bot
  · exact hv.le_eq (Derives.var_iff.mp he)

/-- **The open specification** (M8): the graph of `qa`, the declared negative evidence
{guard failure, wrong first field}. -/
def specM8 : Spec (Val (.pair .nat .nat)) where
  dom := A
  iface := X
  graph := qa.graph.graph
  invariant := qa.graph.invariant
  obs := Total
  negEv := negM8
  negEv_invariant := negM8_invariant
  negEv_excl ρ v hv hn hg := by
    rcases hn with hr | hf
    · exact hr.excl hv hg.2
    · exact hf (congrArg fstVal (graph_eq hv hg))

/-- The negative run of the declared evidence: at each observation, one full result whose residual
is the declared negative evidence there. -/
def runM8 : Run specM8 false where
  results r := ∃ v, Total v ∧ r = ⟨v, 0, fun σ => negM8 σ v, Option.none⟩
  obs_full _ h _ := by obtain ⟨v, hv, rfl⟩ := h; exact hv

theorem runM8_sound : NegSound runM8 := by
  rintro _ ⟨v, -, rfl⟩ - σ - hs
  exact hs

theorem runM8_covers : NegCoversRules runM8 := by
  intro v hv ρ ⟨σ, hA, hag⟩ hn
  exact Run.rel_of_mem runM8 (res := ⟨v, 0, fun σ => negM8 σ v, Option.none⟩) ⟨v, hv, rfl⟩ rfl hA hag
    (negM8_invariant v ρ σ hag hn)

/-- No rule holds for `(2, 8)` at `(2, 7)`: the guard passes and the first field is right. -/
theorem no_rule_28 : ¬ negM8 (at_ 2 7) (.pair (.ofNat 2) (.ofNat 8)) := by
  have he : qa.env 0 (at_ 2 7) = .cons (.pair (.ofNat 2) (.ofNat 7)) .nil := by
    rw [qa.env_eq, pub_27]
  rintro (hr | hf)
  · rw [he] at hr
    exact hr.excl (.pair (Total.ofNat 2) (Total.ofNat 7))
      ((qa.graph_iff 2 7 (.pair (.ofNat 2) (.ofNat 7))).mpr ⟨by decide, rfl⟩).2
  · apply hf
    show fstVal (.pair (.ofNat 2) (.ofNat 8) : Val (.pair .nat .nat)) = fstVal ((qa.env 0 (at_ 2 7)).get .here)
    rw [he]; rfl

/-- `(2, 8)` is not in the graph at `(2, 7)`. -/
theorem not_graph_28 : ¬ specM8.graph (at_ 2 7) (.pair (.ofNat 2) (.ofNat 8)) := by
  intro h
  have h' : selGraph qa.sel qa.body (pairAt (at_ 2 7) qa.pub, ()) (.pair (.ofNat 2) (.ofNat 8)) := h
  rw [pub_27, qa.graph_iff] at h'
  exact absurd h'.2 (by decide)

/-- The result "`(2, 8)`, wherever the public pair is `(2, 7)`". -/
def res28 : KicsLean.Graph.Result (Val (.pair .nat .nat)) :=
  ⟨.pair (.ofNat 2) (.ofNat 8), 0, fun σ => pairAt σ qa.pub = .pair (.ofNat 2) (.ofNat 7), Option.none⟩

/-- **C7 (M8).** The open specification's run is negatively sound and covers its rules;
refutation completeness is false (witness `(2, 8)` at `(2, 7)`); and the result `res28` is a direct
refutation of the graph (graph valid) and not a certified negative answer (not evidence valid). -/
theorem c7 :
    NegSound runM8 ∧ NegCoversRules runM8 ∧ ¬ RefComplete specM8 ∧
    Valid specM8 false res28 ∧ ¬ EvValid specM8 false res28 := by
  refine ⟨runM8_sound, runM8_covers, ?_, ?_, ?_⟩
  · intro hk
    exact no_rule_28 (hk _ (.pair (Total.ofNat 2) (Total.ofNat 8)) (at_ 2 7)
      (KicsLean.NegProjection.public_of_mem X (dom_at 2 7)) not_graph_28)
  · refine ⟨rfl, .pair (Total.ofNat 2) (Total.ofNat 8), fun σ _ hs hg => ?_⟩
    have hg' : selGraph qa.sel qa.body (pairAt σ qa.pub, ()) (.pair (.ofNat 2) (.ofNat 8)) := hg
    rw [hs, qa.graph_iff] at hg'
    exact absurd hg'.2 (by decide)
  · rintro ⟨-, -, h⟩
    exact no_rule_28 (h (at_ 2 7) (dom_at 2 7) pub_27)

/-! ## T4 (M9): three replies -/

/-- The open specification's rules, by name: each establishes its disjunct of the declared
negative evidence. -/
def rulesM8 : RuleSet specM8 where
  R := M8Rule
  holds
    | .guardFails, ρ, _ => AbsRule (qa.env 0 ρ) qa.body
    | .wrongFirst, ρ, v => fstVal v ≠ inFst ρ
  sound
    | .guardFails, _, _, h => .inl h
    | .wrongFirst, _, _, h => .inr h

/-- At `(2, 7)`, about `(2, 8)`: excluded, by a direct refutation. -/
def reply28 : NegReply specM8 rulesM8 (at_ 2 7) (.pair (.ofNat 2) (.ofNat 8)) :=
  .excluded (.pair (Total.ofNat 2) (Total.ofNat 8)) not_graph_28

/-- At `(0, 7)`, about `(0, 7)`: certified, by the rule "the guard fails" (NEG4's `guardProjAtom`). -/
def reply07 : NegReply specM8 rulesM8 (at_ 0 7) (.pair (.ofNat 0) (.ofNat 7)) :=
  .certified .guardFails (.pair (Total.ofNat 0) (Total.ofNat 7))
    (absRule?_sound (n := .guardProjAtom) (by rw [qa.env_eq, pub_07]; rfl))

/-- The certified reply's rule is justified: "the first field is wrong" does not hold at `(0, 7)`
for `(0, 7)`, so it could not be named there. -/
theorem wrongFirst_fails : ¬ rulesM8.holds .wrongFirst (at_ 0 7) (.pair (.ofNat 0) (.ofNat 7)) := by
  intro h
  apply h
  show fstVal (.pair (.ofNat 0) (.ofNat 7) : Val (.pair .nat .nat)) = fstVal ((qa.env 0 (at_ 0 7)).get .here)
  rw [qa.env_eq, pub_07]; rfl

/-- The run with no nodes is cut by the budget at stage 0. -/
theorem cut_noNodes : Cleap.Bridge.Graph.roundCuts 0 (KicsLean.roundI qa.ctx 0
    (Cleap.Bridge.ISchedule.noNodes Cleap.Bridge.defaultSchedule) qa.L 0) = [⟨.budget, 0, none⟩] := by
  decide +kernel

/-- At `(2, 7)`, about `(2, 7)`, with no nodes: unanswered, cut by the budget. -/
def replyCut : NegReply specM8 rulesM8 (at_ 2 7) (.pair (.ofNat 2) (.ofNat 7)) :=
  .unanswered (.cut ⟨.budget, 0, none⟩)

/-- **T4 (M9).** Three different outcomes; `(2, 8)` at `(2, 7)` has no certified reply. -/
theorem t4 :
    reply28.kind = .excluded ∧ reply07.kind = .certified ∧ replyCut.kind = .unanswered ∧
    (∀ d : NegReply specM8 rulesM8 (at_ 2 7) (.pair (.ofNat 2) (.ofNat 8)), d.kind ≠ .certified) :=
  ⟨rfl, rfl, rfl, NegReply.no_certified no_rule_28⟩

/-! ## Axioms (acceptance criterion 1) -/

/-- info: 'Cleap.Bridge.G4Query.qaM_refused' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms qaM_refused
/-- info: 'Cleap.Bridge.G4Query.qaM.closed_covered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms qaM.closed_covered
/--
info: 'Cleap.Bridge.G4Query.sound_readable' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms sound_readable
/--
info: 'Cleap.Bridge.G4Query.covers_readable' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms covers_readable
/--
info: 'Cleap.Bridge.G4Query.c5' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms c5
/--
info: 'Cleap.Bridge.G4Query.c6_request' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms c6_request
/--
info: 'Cleap.Bridge.G4Query.c7' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms c7
/--
info: 'Cleap.Bridge.G4Query.t4' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms t4

end

end Cleap.Bridge.G4Query
