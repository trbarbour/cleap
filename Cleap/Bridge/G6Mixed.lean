import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.PairEnvAtomMixed
import Cleap.Bridge.TargetCompare

/-!
# Cleap.Bridge.G6Mixed: a number input and a pair input in one query (step G6.5, D3)

doc/TASK-G6.md G6.5, D3, U7; Fable's G6 plan (G6.5 by hand, the emitter not extended). The query

  `mx := let p : N × N := free; let x : N := free; atom!(x ≤ p.1) &> p`

with **both** binders public: a pair and a number. Since step G7.3 (doc/TASK-G7.md) the parts are
generated: `#logic_pair_source mx` (one operand representation, `PairEnvAtomMixed`'s GSAm/GCAm),
then `#logic_graph mx public p x` and the sound/covers requests on the joint route. The hand parts
below are **H1's references only** (G7 acceptance criterion 1): `#compare_target` checks each
generated statement against its hand target (definitional equality, library frontier, axioms). The
hand parts, from library theorems only:

* the readers: the guard by `PairEnvAtomMixed` (an atom on a projection and a scalar), the result by
  the realisation's variable rule;
* soundness and coverage of the graph (`graphSound_of_readers`, `graphCovers_of_readers`): with both
  binders public, the readers keep the valuation and no extension is needed (unlike step G5);
* the user's statements over the decoded inputs from D2, with the selection of two typed binders
  `(pairB [0], holeB N.L [1])` (disjoint footprints, `Binder.lean`);
* asymmetric data: at `p = (3, 7)`, `x = 2` gives `(3, 7)`; `x = 5` gives nothing (it would give
  `(3, 7)` if the atom read the second field).
-/

namespace Cleap.Bridge.G6Mixed

open Cleap.Std (N)
open KicsLean (Valuation Supply LinAtom)
open Cleap.Source (Val Total Derives Le Env Tm)
open Cleap.Bridge.Graph (selGraph CandRep LateRep Dom pairAt numAt EnvReads envQuery OpenAt Binders
  holeB pairB)
open Cleap.Bridge.PairEnvKit (Real HoleScalar)
open Cleap.Bridge.PairEnvAtom (letProj)
open Cleap.Bridge.PairEnvJoint (Keeps)
open Cleap.Bridge.PairFrame (OK)
open Cleap.Bridge (scalarView defaultSchedule Faithful)

noncomputable section

set_option linter.unusedVariables false in
/-- **D3's query**: a pair and a number, both public. -/
@[logic] def mx : N × N := let p : N × N := free; let x : N := free; atom!(x ≤ p.1) &> p

/-! ## Step G7.3: generated

The joint route reads the atom on a projection and a scalar binder (H3), and the graph requests take
it for a pair and a number, both public (`graphSound_of_readers`, `graphCovers_of_readers`, D2). -/

/--
info: mx.sourceA: the answers of `Cleap.Bridge.G6Mixed.mx` are exactly the observations of its source term (joint reading), registered as `source`:
  let p := free; let x := free; atom!(x ≤ p.1) &> p
-/
#guard_msgs in
#logic_pair_source mx
/--
info: #logic_graph Cleap.Bridge.G6Mixed.mx: public inputs p : N × N, x : N (in this order); private bindings: none
observation: the result, of type N × N
mx.graph: the graph, relating each public input to the results it admits
mx.graph_iff: at the input p₁, p₂, x, the result v is in the graph exactly when x ≤ p₁ ∧ v = Val.pair (Val.ofNat p₁) (Val.ofNat p₂)
-/
#guard_msgs in
#logic_graph mx public p x
/--
info: #logic_graph_sound Cleap.Bridge.G6Mixed.mx:
  mx.soundAt: at each public input, every result the search represents is in the graph; it holds at every schedule
  mx.soundAtRead: the same, read through mx.graph_iff
  mx.soundOfGraph: the closed soundness, by hiding the input
-/
#guard_msgs in
#logic_graph_sound mx
/--
info: #logic_graph_covers Cleap.Bridge.G6Mixed.mx at `Cleap.Bridge.defaultSchedule`:
  mx.coversAt: at each public input, every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  mx.coversAtRead: the same, read through mx.graph_iff
  mx.coveredOfGraph: the closed coverage, by hiding the input
-/
#guard_msgs in
#logic_graph_covers mx

/-! ## The parts, by hand (H1's reference only)

**Kept as the hand target of step G7's comparison (H1), not used by any claim**: the generated
declarations above are compared with these (`#compare_target`, below), and the data tests use the
generated statements. -/

/-- The realisation of the two bindings: the pair hole on `[0]`, the number hole on `[1]`. -/
def R2 : Real ((Cleap.Bridge.PairEnv.Binds.nil.snoc (.free : Tm [] (.pair .nat .nat))).snoc
    (.free : Tm [.pair .nat .nat] .nat)) :=
  Real.free (α := Cleap.Std.N.L) (Real.free (α := Prod.L Cleap.Std.N.L Cleap.Std.N.L) Real.nil [0]) [1]

/-- The interface: both public roots. -/
def X : KicsLean.NegProjection.Interface := ⟨[[0], [1]]⟩

/-- The public environment (all of it: both binders are public). -/
def envM : Nat → Valuation → Env [.nat, .pair .nat .nat] := fun _ => R2.env

theorem envM_reads : EnvReads X envM := Cleap.Bridge.Graph.envReads_real R2 (by decide)

/-- The guard `let z := p.1; atom (x - z ≤ 0)` and the result `p`, under `x` and `p`. -/
def ecM : Tm [.nat, .pair .nat .nat] .bit :=
  letProj [.fst] (.there .here) (.atom .le [(1, .there .here), (-1, .here)] 0)
def eM : Tm [.nat, .pair .nat .nat] (.pair .nat .nat) := .var (.there .here)

/-- The open term at both public binders. -/
def bodyM : Tm [.nat, .pair .nat .nat] (.pair .nat .nat) := .guard ecM eM

/-- The selection: the pair, then the number, both leading unknowns in order. -/
abbrev selM : Cleap.Bridge.Graph.Sel := [⟨0, .pair .nat .nat⟩, ⟨0, .nat⟩]

example : source% mx = .let_ .free (.let_ .free bodyM) := rfl

theorem openedM : OpenAt selM (source% mx) bodyM := OpenAt.pub (OpenAt.pub (OpenAt.done _))

/-- **The graph** of `mx` with `p` and `x` public. -/
def graphM : KicsLean.Graph.Query (Val (.pair .nat .nat)) := envQuery X envM envM_reads bodyM

/-- The posted atom: the number on `[1]` minus field 0 of the pair on `[0]`, at most 0. -/
def aM : LinAtom := ⟨[(.prog [1], 1), (.arg 0 (.prog [0]), -1)], 0, .le⟩

/-- The result's target: the pair hole on `[0]`. -/
def TM : Prod.L Cleap.Std.N.L Cleap.Std.N.L := Prod.L.hole (.prog [0])

/-- The key equation. -/
theorem mx_shape (n : Nat) :
    mx.L n Supply.root = Prod.L.guard (Cleap.Supply.site 2 Supply.root).id (.atom aM) TM := by
  cases n <;> rfl

/-- The readers. -/
def GM (_ : Nat) (σ : Valuation) : Prop := aM.truth σ = true
def RM (_ : Nat) (σ : Valuation) (w : N × N) : Prop := KicsLean.Instance σ TM w

theorem naTM : KicsLean.BranchTerm.NoAtom TM := KicsLean.BranchTerm.noAtom_hole _

theorem hP (n : Nat) (σ : Valuation) (w : N × N) (_ : OK mx.ctx σ) :
    KicsLean.JointSem.semA σ (mx.R.run n Supply.root) = .value w ↔ GM n σ ∧ RM n σ w := by
  show KicsLean.JointSem.semA σ (mx.L n Supply.root) = _ ↔ _
  rw [mx_shape n]
  exact Cleap.Bridge.PairEnvAtom.guard_atom_value σ _ aM naTM w

/-- The outer number variable `x` posts its root. -/
def outerX : Cleap.Source.Var [.nat, .pair .nat .nat] .nat → Option KicsLean.ID
  | .here => some (.prog [1])
  | .there _ => none

theorem outerX_reads (n : Nat) {σ : Valuation} (hσ : OK mx.ctx σ) :
    ∀ u i, outerX u = some i → ((envM n σ).get u).num? = KicsLean.N.L.decode (σ i) := by
  intro u i h
  cases u with
  | here => cases h; exact Cleap.Bridge.PairEnvAtomMixed.scalar_read hσ (by decide)
  | there _ => cases h

theorem postedM :
    Cleap.Bridge.PairEnvAtomMixed.postedTermsM [0] outerX [.fst] [(1, .there .here), (-1, .here)] =
      some aM.terms := rfl

theorem sG (n : Nat) (σ : Valuation) (hσ : OK mx.ctx σ) (h : GM n σ) :
    Derives (envM n σ) ecM .one :=
  Cleap.Bridge.PairEnvAtomMixed.GSAm (α₁ := Cleap.Std.N.L) (α₂ := Cleap.Std.N.L)
    (E := envM n) (x := .there .here) hσ (by decide) rfl (outerX_reads n hσ) [.fst] _ postedM .le 0 h

theorem cG (n : Nat) (σ : Valuation) (hσ : OK mx.ctx σ) (d : Derives (envM n σ) ecM .one) :
    GM n σ :=
  Cleap.Bridge.PairEnvAtomMixed.GCAm (α₁ := Cleap.Std.N.L) (α₂ := Cleap.Std.N.L)
    (E := envM n) (x := .there .here) hσ (by decide) rfl (outerX_reads n hσ) [.fst] _ postedM .le 0 d

theorem sR (n : Nat) (σ : Valuation) (w : N × N) (hσ : OK mx.ctx σ) (h : RM n σ w) :
    Derives (envM n σ) eM (Faithful.enc w) :=
  Cleap.Bridge.PairEnvKit.FS.var (fun _ => rfl) σ w hσ h

theorem cR (n : Nat) (σ : Valuation) (w : N × N) (hσ : OK mx.ctx σ)
    (d : Derives (envM n σ) eM (Faithful.enc w)) : RM n σ w :=
  Cleap.Bridge.PairEnvKit.FC.var (fun _ => rfl) σ w hσ d

theorem keepsM : Keeps mx.ctx envM ecM eM GM RM := Cleap.Bridge.PairEnvJoint.Keeps.of cG cR

/-! ## D3: soundness and coverage of the graph -/

theorem graphSoundM : KicsLean.Graph.GraphSound graphM (CandRep mx.ctx mx.L scalarView) :=
  Cleap.Bridge.Graph.graphSound_of_readers envM_reads mx.good mx.typed hP sG sR

theorem graphCoversM : KicsLean.Graph.GraphCovers (Dom mx.ctx X) graphM
    (LateRep mx.ctx defaultSchedule mx.L scalarView) :=
  Cleap.Bridge.Graph.graphCovers_of_readers envM_reads defaultSchedule
    Cleap.Bridge.defaultSchedule_resource Cleap.Bridge.defaultSchedule_leaf mx.R mx.good mx.typed
    mx.keyCons mx.legal mx.bbranching hP sG sR keepsM

/-! ## D3: the user's statements, from D2 with two typed binders -/


/-- The selection's binders: the pair on `[0]`, the number on `[1]`. -/
def bsM : Binders selM := (pairB [0], (holeB Cleap.Std.N.L [1], ()))

theorem envM_binders (σ : Valuation) :
    envM 0 σ = Cleap.Bridge.Graph.Sel.extend selM (Binders.dec selM bsM σ) .nil := rfl

/-- **D3, soundness over the decoded inputs**: wherever the pair is `(k, j)` and the number is `x`,
a represented value is in the user's graph there. -/
theorem soundAtM : ∀ (k j x : Nat) (σ : Valuation) v,
    pairAt σ [0] = .pair (Val.ofNat k) (Val.ofNat j) → numAt σ [1] = Val.ofNat x →
      CandRep mx.ctx mx.L scalarView σ v →
        selGraph selM bodyM (.pair (Val.ofNat k) (Val.ofNat j), (Val.ofNat x, ())) v :=
  fun _ _ _ σ v hp hx hr => Cleap.Bridge.Graph.soundAt_binders envM_reads bsM envM_binders
    graphSoundM _ σ v (show (pairAt σ [0], numAt σ [1], ()) = _ by rw [hp, hx] <;> rfl) hr

/-- **D3, coverage over the decoded inputs**: every value of the user's graph at `(k, j)` and `x` is
represented late at a valuation of the domain whose inputs are those. -/
theorem coversAtM : ∀ (k j x : Nat) v,
    selGraph selM bodyM (.pair (Val.ofNat k) (Val.ofNat j), (Val.ofNat x, ())) v →
      ∃ σ, Dom mx.ctx X σ ∧ pairAt σ [0] = .pair (Val.ofNat k) (Val.ofNat j) ∧
        numAt σ [1] = Val.ofNat x ∧ LateRep mx.ctx defaultSchedule mx.L scalarView σ v := by
  intro k j x v hg
  obtain ⟨σ, hσ, hdec, hr⟩ := Cleap.Bridge.Graph.coversAt_binders_dec envM_reads bsM envM_binders
    (by decide) (show mx.ctx [0] = some (.data (.prod .nat .nat)) ∧ mx.ctx [1] = some (.data .nat) ∧ True
      from ⟨by decide, by decide, trivial⟩)
    (show (∀ q ∈ [[0]], q ∉ [[1]] ++ []) ∧ (∀ q ∈ [[1]], q ∉ ([] : List (List Nat))) ∧ True from
      ⟨by decide, fun _ _ h => (nomatch h), trivial⟩) graphCoversM
    (us := (_, (_, ()))) (show _ ∧ _ ∧ True from
      ⟨Total.pair (Total.ofNat k) (Total.ofNat j), Total.ofNat x, trivial⟩) v hg
  exact ⟨σ, hσ, congrArg Prod.fst hdec, congrArg (fun u => u.2.1) hdec, hr⟩

/-! ## H1: the generated statements against the hand targets -/

/--
info: #compare_target Cleap.Bridge.G6Mixed.mx.graphSound against Cleap.Bridge.G6Mixed.graphSoundM:
  statement: definitionally equal (default transparency)
  library frontier: equal (18 constants)
  generated closure: no hand declaration
  axioms: [Quot.sound, propext]
-/
#guard_msgs in
#compare_target mx.graphSound graphSoundM
/--
info: #compare_target Cleap.Bridge.G6Mixed.mx.graphCovers against Cleap.Bridge.G6Mixed.graphCoversM:
  statement: definitionally equal (default transparency)
  library frontier: equal (30 constants)
  generated closure: no hand declaration
  axioms: [Quot.sound, propext]
-/
#guard_msgs in
#compare_target mx.graphCovers graphCoversM
/--
info: #compare_target Cleap.Bridge.G6Mixed.mx.soundAt against Cleap.Bridge.G6Mixed.soundAtM:
  statement: definitionally equal (default transparency)
  library frontier: equal (19 constants)
  generated closure: no hand declaration
  axioms: [Quot.sound, propext]
-/
#guard_msgs in
#compare_target mx.soundAt soundAtM frontier_may_differ
/--
info: #compare_target Cleap.Bridge.G6Mixed.mx.coversAt against Cleap.Bridge.G6Mixed.coversAtM:
  statement: definitionally equal (default transparency)
  library frontier: differs; only generated: [And.left, And.right, Exists.elim]; only hand: []
  generated closure: no hand declaration
  axioms: [Quot.sound, propext]
-/
#guard_msgs in
#compare_target mx.coversAt coversAtM frontier_may_differ

/-! ## Asymmetric data: `p = (3, 7)`, on the generated statements -/

abbrev in37 : Val (.pair .nat .nat) := .pair (Val.ofNat 3) (Val.ofNat 7)

/-- At `x = 2`: `2 ≤ 3`, so `(3, 7)` is in the graph. -/
theorem graph2 : selGraph selM bodyM (in37, (Val.ofNat 2, ())) in37 :=
  ⟨Total.pair (Total.ofNat 3) (Total.ofNat 7),
    .guard (Derives.let_ (u := Val.ofNat 3) (.fst (.var (.pair (Le.refl _) .bot))) (.atom rfl rfl))
      (.var (Le.refl _))⟩

/-- So it is covered, at a valuation whose pair is `(3, 7)` and whose number is 2. -/
theorem covers2 : ∃ σ, Dom mx.ctx X σ ∧ pairAt σ [0] = in37 ∧ numAt σ [1] = Val.ofNat 2 ∧
    LateRep mx.ctx defaultSchedule mx.L scalarView σ in37 :=
  mx.coversAt 3 7 2 _ graph2

/-- At `x = 5`: `5 ≤ 3` fails, so the graph is empty (reading the second field, `5 ≤ 7`, would not). -/
theorem not_graph5 (v : Val (.pair .nat .nat)) : ¬ selGraph selM bodyM (in37, (Val.ofNat 5, ())) v := by
  rintro ⟨ht, hd⟩
  rcases Derives.guard_iff.mp hd with rfl | ⟨hc, -⟩
  · cases ht
  · obtain ⟨z, hz, ha⟩ := Derives.let_iff.mp hc
    have hle : z ⊑ Val.ofNat 3 := by
      rcases Derives.fst_iff.mp hz with rfl | hz'
      · exact .bot
      · cases Derives.var_iff.mp hz' with | pair h₁ _ => exact h₁
    have ha' : Derives (.cons (Val.ofNat 3)
        (Cleap.Bridge.Graph.Sel.extend selM (in37, (Val.ofNat 5, ())) .nil))
        (.atom .le [(1, .there .here), (-1, .here)] 0) .one :=
      ha.env_mono (Cleap.Source.Env.Le.cons hle (fun _ _ => Le.refl _))
    rcases Derives.atom_iff.mp ha' with h | ⟨-, s, hs, ht⟩
    · cases h
    · rw [show Cleap.Source.linVal _ _ = some 2 from rfl] at hs
      cases hs
      exact absurd ht (by decide)

/-- So nothing is represented wherever the pair is `(3, 7)` and the number 5. -/
theorem refused5 (σ : Valuation) (hp : pairAt σ [0] = in37) (hx : numAt σ [1] = Val.ofNat 5)
    (v : Val (.pair .nat .nat)) : ¬ CandRep mx.ctx mx.L scalarView σ v :=
  fun hr => not_graph5 v (mx.soundAt 3 7 5 σ v hp hx hr)

end

end Cleap.Bridge.G6Mixed

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.G6Mixed.graphSoundM' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.G6Mixed.graphSoundM
/--
info: 'Cleap.Bridge.G6Mixed.graphCoversM' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.G6Mixed.graphCoversM
/--
info: 'Cleap.Bridge.G6Mixed.soundAtM' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.G6Mixed.soundAtM
/--
info: 'Cleap.Bridge.G6Mixed.coversAtM' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.G6Mixed.coversAtM
/--
info: 'Cleap.Bridge.G6Mixed.covers2' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.G6Mixed.covers2
/--
info: 'Cleap.Bridge.G6Mixed.refused5' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.G6Mixed.refused5
