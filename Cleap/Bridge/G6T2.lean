import Cleap.Bridge.G5Pair
import Cleap.Bridge.Binder
import Cleap.Bridge.TargetCompare

/-!
# Cleap.Bridge.G6T2: a binder's type and the result's type are independent (step G6, T2)

doc/TASK-G6.md T2; Fable's ruling on T2 (both halves by hand, like G6.5). Two queries with one public
binder each, whose result type differs from the binder's. Since step G7 (doc/TASK-G7.md) both are
generated (the joint route, with a number result for (b)); the hand proofs below are **H1's
references only**, compared with the generated statements by `#compare_target`:

* **(a) a number binder, a pair result**:
  `nq := let x : N := free; let p : N × N := free; atom!(x ≤ p.1) &> p`, `x` public, `p` private (the
  shape of step G5, with the roles of the types swapped). The binder is the hole-realised number
  binder `holeB N.L [0]`, the same one as in `Cleap/Bridge/G6Mixed.lean`.
* **(b) a pair binder, a number result**: `Cleap.Bridge.G5Pair.pqN :=
  let p : N × N := free; let y : N := free; atom!(p.1 ≤ y) &> y`, `p` public, `y` private: step G5.4's
  `pq` with the result `y` instead of `(y, y)`. Since G7 `#logic_pair_source pqN` accepts a number
  guard as the root (`Cleap/Bridge/G5Pair.lean`).

Both conclude the user's statements from D2 (`coversAt_binders_dec`, `soundAt_binders`), and are
checked on asymmetric data.
-/

namespace Cleap.Bridge.G6T2

open Cleap.Std (N)
open KicsLean (Valuation Supply LinAtom)
open Cleap.Source (Val Total Derives Le Env Tm)
open Cleap.Bridge.Graph (selGraph CandRep LateRep Dom iface pairAt numAt EnvReads envQuery OpenAt
  Binders holeB pairB PubExt)
open Cleap.Bridge.PairEnvKit (Real HoleScalar extE)
open Cleap.Bridge.PairEnvAtom (letProj)
open Cleap.Bridge.PairEnvJoint (Keeps)
open Cleap.Bridge.PairFrame (OK)
open Cleap.Bridge (scalarView defaultSchedule Faithful)

noncomputable section


/-! ## (a) A number binder, a pair result -/

namespace A

set_option linter.unusedVariables false in
/-- **T2 (a)**: the number `x` public, the pair `p` private, the result `p`. -/
@[logic] def nq : N × N := let x : N := free; let p : N × N := free; atom!(x ≤ p.1) &> p

/-! Since step G7.3: generated (a number public, a pair private: the extension rule). The hand parts
below are H1's reference only, compared with these at the end of the section. -/

/--
info: nq.sourceA: the answers of `Cleap.Bridge.G6T2.A.nq` are exactly the observations of its source term (joint reading), registered as `source`:
  let x := free; let p := free; atom!(x ≤ p.1) &> p
-/
#guard_msgs in
#logic_pair_source nq
/--
info: #logic_graph Cleap.Bridge.G6T2.A.nq: public input x : N; private bindings: free p
observation: the result, of type N × N
nq.graph: the graph, relating each public input to the results it admits
nq.graph_iff: at the input x, the result v is in the graph exactly when ∃ p₁ p₂, x ≤ p₁ ∧ v = Val.pair (Val.ofNat p₁) (Val.ofNat p₂) (the existential form: the private pair contributes two numbers, p₁ and p₂, shared by every projection of it)
-/
#guard_msgs in
#logic_graph nq public x
/--
info: #logic_graph_sound Cleap.Bridge.G6T2.A.nq:
  nq.soundAt: at each public input, every result the search represents is in the graph; it holds at every schedule
  nq.soundAtRead: the same, read through nq.graph_iff
  the closed soundness is `Cleap.Bridge.G6T2.A.nq.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in
#logic_graph_sound nq
/--
info: #logic_graph_covers Cleap.Bridge.G6T2.A.nq at `Cleap.Bridge.defaultSchedule`:
  nq.coversAt: at each public input, every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  nq.coversAtRead: the same, read through nq.graph_iff
  the closed coverage is `Cleap.Bridge.G6T2.A.nq.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in
#logic_graph_covers nq

/-- The realisation of the public binding: the number hole on `[0]`. -/
def Rx : Real (Cleap.Bridge.PairEnv.Binds.nil.snoc (.free : Tm [] .nat)) :=
  Real.free (α := Cleap.Std.N.L) Real.nil [0]

def pubX : Nat → Valuation → Env [.nat] := fun _ => Rx.env

theorem pubX_reads : EnvReads (iface [0]) pubX := Cleap.Bridge.Graph.envReads_real Rx (by decide)

/-- The whole environment: `p`, the pair hole on `[1]`, over the public one. -/
abbrev envA (n : Nat) : Valuation → Env [.pair .nat .nat, .nat] :=
  extE (Prod.L Cleap.Std.N.L Cleap.Std.N.L) [1] (pubX n)

/-- The guard `let z := p.1; atom (x - z ≤ 0)` and the result `p`, under `p` and `x`. -/
def ecA : Tm [.pair .nat .nat, .nat] .bit :=
  letProj [.fst] .here (.atom .le [(1, .there (.there .here)), (-1, .here)] 0)
def eA : Tm [.pair .nat .nat, .nat] (.pair .nat .nat) := .var .here

def bodyA : Tm [.nat] (.pair .nat .nat) := .let_ .free (.guard ecA eA)

example : source% nq = .let_ .free bodyA := rfl

theorem openedA : OpenAt [⟨0, .nat⟩] (source% nq) bodyA := OpenAt.pub (OpenAt.done _)

def graphA : KicsLean.Graph.Query (Val (.pair .nat .nat)) := envQuery (iface [0]) pubX pubX_reads bodyA

def aA : LinAtom := ⟨[(.prog [0], 1), (.arg 0 (.prog [1]), -1)], 0, .le⟩

def TA : Prod.L Cleap.Std.N.L Cleap.Std.N.L := Prod.L.hole (.prog [1])

theorem nq_shape (n : Nat) :
    nq.L n Supply.root = Prod.L.guard (Cleap.Supply.site 2 Supply.root).id (.atom aA) TA := by
  cases n <;> rfl

def GA (_ : Nat) (σ : Valuation) : Prop := aA.truth σ = true
def RA (_ : Nat) (σ : Valuation) (w : N × N) : Prop := KicsLean.Instance σ TA w

theorem hP (n : Nat) (σ : Valuation) (w : N × N) (_ : OK nq.ctx σ) :
    KicsLean.JointSem.semA σ (nq.R.run n Supply.root) = .value w ↔ GA n σ ∧ RA n σ w := by
  show KicsLean.JointSem.semA σ (nq.L n Supply.root) = _ ↔ _
  rw [nq_shape n]
  exact Cleap.Bridge.PairEnvAtom.guard_atom_value σ _ aA (KicsLean.BranchTerm.noAtom_hole _) w

/-- The outer number variable `x` posts its root. -/
def outerX : Cleap.Source.Var [.pair .nat .nat, .nat] .nat → Option KicsLean.ID
  | .there .here => some (.prog [0])
  | _ => none

theorem outerX_reads (n : Nat) {σ : Valuation} (hσ : OK nq.ctx σ) :
    ∀ u i, outerX u = some i → ((envA n σ).get u).num? = KicsLean.N.L.decode (σ i) := by
  intro u i h
  match u, h with
  | .there .here, h => cases h; exact Cleap.Bridge.PairEnvAtomMixed.scalar_read hσ (by decide)

theorem postedA :
    Cleap.Bridge.PairEnvAtomMixed.postedTermsM [1] outerX [.fst] [(1, .there (.there .here)), (-1, .here)] =
      some aA.terms := rfl

theorem sG (n : Nat) (σ : Valuation) (hσ : OK nq.ctx σ) (h : GA n σ) : Derives (envA n σ) ecA .one :=
  Cleap.Bridge.PairEnvAtomMixed.GSAm (α₁ := Cleap.Std.N.L) (α₂ := Cleap.Std.N.L)
    (E := envA n) (x := .here) hσ (by decide) rfl (outerX_reads n hσ) [.fst] _ postedA .le 0 h

theorem cG (n : Nat) (σ : Valuation) (hσ : OK nq.ctx σ) (d : Derives (envA n σ) ecA .one) : GA n σ :=
  Cleap.Bridge.PairEnvAtomMixed.GCAm (α₁ := Cleap.Std.N.L) (α₂ := Cleap.Std.N.L)
    (E := envA n) (x := .here) hσ (by decide) rfl (outerX_reads n hσ) [.fst] _ postedA .le 0 d

theorem sR (n : Nat) (σ : Valuation) (w : N × N) (hσ : OK nq.ctx σ) (h : RA n σ w) :
    Derives (envA n σ) eA (Faithful.enc w) :=
  Cleap.Bridge.PairEnvKit.FS.var (fun _ => rfl) σ w hσ h

theorem cR (n : Nat) (σ : Valuation) (w : N × N) (hσ : OK nq.ctx σ)
    (d : Derives (envA n σ) eA (Faithful.enc w)) : RA n σ w :=
  Cleap.Bridge.PairEnvKit.FC.var (fun _ => rfl) σ w hσ d

theorem keepsA : Keeps nq.ctx envA ecA eA GA RA := Cleap.Bridge.PairEnvJoint.Keeps.of cG cR

theorem graphSoundA : KicsLean.Graph.GraphSound graphA (CandRep nq.ctx nq.L scalarView) :=
  Cleap.Bridge.Graph.graphSound_of_readers_priv pubX_reads nq.good nq.typed hP sG sR

theorem graphCoversA : KicsLean.Graph.GraphCovers (Dom nq.ctx (iface [0])) graphA
    (LateRep nq.ctx defaultSchedule nq.L scalarView) :=
  Cleap.Bridge.Graph.graphCovers_of_readers_ext pubX_reads defaultSchedule
    Cleap.Bridge.defaultSchedule_resource Cleap.Bridge.defaultSchedule_leaf nq.R nq.good nq.typed
    nq.keyCons nq.legal nq.bbranching hP
    (Cleap.Bridge.Graph.realises_priv (α' := Prod.L Cleap.Std.N.L Cleap.Std.N.L) pubX_reads
      (by decide) (by decide) ecA eA) keepsA

/-- The one binder: the number on `[0]`. -/
def bsA : Binders [⟨0, .nat⟩] := (holeB Cleap.Std.N.L [0], ())

/-- **T2 (a), soundness**: wherever the number is `x`, a represented value is in the user's graph. -/
theorem soundAtA (x : Nat) (σ : Valuation) (v : Val (.pair .nat .nat)) (hx : numAt σ [0] = Val.ofNat x)
    (hr : CandRep nq.ctx nq.L scalarView σ v) : selGraph [⟨0, .nat⟩] bodyA (Val.ofNat x, ()) v :=
  Cleap.Bridge.Graph.soundAt_binders pubX_reads bsA (fun _ => rfl) graphSoundA _ σ v
    (show (numAt σ [0], ()) = _ by rw [hx] <;> rfl) hr

/-- **T2 (a), coverage**: every value of the user's graph at `x` is represented late at a valuation
of the domain whose number is `x`. -/
theorem coversAtA (x : Nat) (v : Val (.pair .nat .nat)) (hg : selGraph [⟨0, .nat⟩] bodyA (Val.ofNat x, ()) v) :
    ∃ σ, Dom nq.ctx (iface [0]) σ ∧ numAt σ [0] = Val.ofNat x ∧
      LateRep nq.ctx defaultSchedule nq.L scalarView σ v := by
  obtain ⟨σ, hσ, hdec, hr⟩ := Cleap.Bridge.Graph.coversAt_binders_dec pubX_reads bsA (fun _ => rfl)
    (by decide) (show nq.ctx [0] = some (.data .nat) ∧ True from ⟨by decide, trivial⟩)
    (show (∀ q ∈ [[0]], q ∉ ([] : List (List Nat))) ∧ True from ⟨fun _ _ h => (nomatch h), trivial⟩)
    graphCoversA (us := (_, ())) (show Total (Val.ofNat x) ∧ True from ⟨Total.ofNat x, trivial⟩) v hg
  exact ⟨σ, hσ, congrArg Prod.fst hdec, hr⟩

/-- At `x = 2`, `p = (3, 7)` is a value (`2 ≤ 3`)... -/
theorem graph37 : selGraph [⟨0, .nat⟩] bodyA (Val.ofNat 2, ()) (.pair (Val.ofNat 3) (Val.ofNat 7)) :=
  ⟨Total.pair (Total.ofNat 3) (Total.ofNat 7),
    Derives.let_ (u := .pair (Val.ofNat 3) (Val.ofNat 7)) .free
      (.guard (Derives.let_ (u := Val.ofNat 3) (.fst (.var (.pair (Le.refl _) .bot))) (.atom rfl rfl))
        (.var (Le.refl _)))⟩

/--
info: #compare_target Cleap.Bridge.G6T2.A.nq.graphSound against Cleap.Bridge.G6T2.A.graphSoundA:
  statement: definitionally equal (default transparency)
  library frontier: equal (18 constants)
  generated closure: no hand declaration
  axioms: [Quot.sound, propext]
-/
#guard_msgs in
#compare_target nq.graphSound graphSoundA
/--
info: #compare_target Cleap.Bridge.G6T2.A.nq.graphCovers against Cleap.Bridge.G6T2.A.graphCoversA:
  statement: definitionally equal (default transparency)
  library frontier: equal (29 constants)
  generated closure: no hand declaration
  axioms: [Quot.sound, propext]
-/
#guard_msgs in
#compare_target nq.graphCovers graphCoversA
/--
info: #compare_target Cleap.Bridge.G6T2.A.nq.soundAt against Cleap.Bridge.G6T2.A.soundAtA:
  statement: definitionally equal (default transparency)
  library frontier: equal (19 constants)
  generated closure: no hand declaration
  axioms: [Quot.sound, propext]
-/
#guard_msgs in
#compare_target nq.soundAt soundAtA frontier_may_differ
/--
info: #compare_target Cleap.Bridge.G6T2.A.nq.coversAt against Cleap.Bridge.G6T2.A.coversAtA:
  statement: definitionally equal (default transparency)
  library frontier: differs; only generated: [And.left, And.right, Exists.elim]; only hand: []
  generated closure: no hand declaration
  axioms: [Quot.sound, propext]
-/
#guard_msgs in
#compare_target nq.coversAt coversAtA frontier_may_differ

theorem covers37 : ∃ σ, Dom nq.ctx (iface [0]) σ ∧ numAt σ [0] = Val.ofNat 2 ∧
    LateRep nq.ctx defaultSchedule nq.L scalarView σ (.pair (Val.ofNat 3) (Val.ofNat 7)) :=
  nq.coversAt 2 _ graph37

/-- ... and `(1, 7)` is not (`2 ≤ 1` fails; `2 ≤ 7`, the second field, would hold). -/
theorem not_graph17 : ¬ selGraph [⟨0, .nat⟩] bodyA (Val.ofNat 2, ()) (.pair (Val.ofNat 1) (Val.ofNat 7)) := by
  rintro ⟨-, hd⟩
  obtain ⟨w, -, hw⟩ := Derives.let_iff.mp hd
  rcases Derives.guard_iff.mp hw with h | ⟨hc, hr⟩
  · cases h
  · have hw1 : w = .pair (Val.ofNat 1) (Val.ofNat 7) :=
      ((Total.pair (Total.ofNat 1) (Total.ofNat 7)).le_eq (Derives.var_iff.mp hr)).symm
    subst hw1
    obtain ⟨z, hz, ha⟩ := Derives.let_iff.mp hc
    have hle : z ⊑ Val.ofNat 1 := by
      rcases Derives.fst_iff.mp hz with rfl | hz'
      · exact .bot
      · cases Derives.var_iff.mp hz' with | pair h₁ _ => exact h₁
    have ha' : Derives (.cons (Val.ofNat 1) (.cons (.pair (Val.ofNat 1) (Val.ofNat 7))
        (Cleap.Bridge.Graph.Sel.extend [⟨0, .nat⟩] (Val.ofNat 2, ()) .nil)))
        (.atom .le [(1, .there (.there .here)), (-1, .here)] 0) .one :=
      ha.env_mono (Cleap.Source.Env.Le.cons hle (fun _ _ => Le.refl _))
    rcases Derives.atom_iff.mp ha' with h | ⟨-, s, hs, ht⟩
    · cases h
    · rw [show Cleap.Source.linVal _ _ = some 1 from rfl] at hs
      cases hs
      exact absurd ht (by decide)

theorem refused17 (σ : Valuation) (hx : numAt σ [0] = Val.ofNat 2) :
    ¬ CandRep nq.ctx nq.L scalarView σ (.pair (Val.ofNat 1) (Val.ofNat 7)) :=
  fun hr => not_graph17 (nq.soundAt 2 σ _ hx hr)

end A

/-! ## (b) A pair binder, a number result -/

namespace B

open Cleap.Bridge.G5Pair (pubP pubP_reads envP ecP aP outerY postedP)

/-! Since step G7.3: generated (a pair public, a number private, a number result: the program at the
root is a number guard, read since step G7 by Fable's ruling B). `#logic_pair_source pqN` runs in
`Cleap/Bridge/G5Pair.lean`. The hand parts below are H1's reference only. -/

/--
info: #logic_graph Cleap.Bridge.G5Pair.pqN: public input p : N × N; private bindings: free y
observation: the result, of type N
G5Pair.pqN.graph: the graph, relating each public input to the results it admits
G5Pair.pqN.graph_iff: at the input p₁, p₂, the number v is in the graph exactly when p₁ ≤ v (on numbers: the private unknown is the result, removed by the one-point rule)
G5Pair.pqN.exists_iff: at the input p₁, p₂, a result exists at every input (the guards hold at the lower endpoint of the private unknown's interval whatever the input); G5Pair.pqN.endpoint_mem: there the result p₁ is one
-/
#guard_msgs in
#logic_graph G5Pair.pqN public p
/--
info: #logic_graph_sound Cleap.Bridge.G5Pair.pqN:
  G5Pair.pqN.soundAt: at each public input, every result the search represents is in the graph; it holds at every schedule
  G5Pair.pqN.soundAtRead: the same, read through G5Pair.pqN.graph_iff
  the closed soundness is `Cleap.Bridge.G5Pair.pqN.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in
#logic_graph_sound G5Pair.pqN
/--
info: #logic_graph_covers Cleap.Bridge.G5Pair.pqN at `Cleap.Bridge.defaultSchedule`:
  G5Pair.pqN.coversAt: at each public input, every result in the graph is represented, assuming the schedule's resource growth and its solver's progress along a leaf
  G5Pair.pqN.coversAtRead: the same, read through G5Pair.pqN.graph_iff
  the closed coverage is `Cleap.Bridge.G5Pair.pqN.sourceA` (a private binder: no closed claim from the graph)
-/
#guard_msgs in
#logic_graph_covers G5Pair.pqN

/-- The result `y`, under `y` and `p`. -/
def eB : Tm [.nat, .pair .nat .nat] .nat := .var .here

def bodyB : Tm [.pair .nat .nat] .nat := .let_ .free (.guard ecP eB)

example : source% G5Pair.pqN = .let_ .free bodyB := rfl

def graphB : KicsLean.Graph.Query (Val .nat) := envQuery (iface [0]) pubP pubP_reads bodyB

def TB : Cleap.Std.N.L := Cleap.Std.N.L.hole (.prog [1])

theorem pqN_shape (n : Nat) :
    G5Pair.pqN.L n Supply.root = Cleap.Std.N.L.guard (Cleap.Supply.site 2 Supply.root).id (.atom aP) TB := by
  cases n <;> rfl

def GB (_ : Nat) (σ : Valuation) : Prop := aP.truth σ = true
def RB (_ : Nat) (σ : Valuation) (w : N) : Prop := KicsLean.Instance σ TB w

/-- The joint meaning of a number guard of an atom over a hole: the hole's, where the atom is true
(the number language's `guard_atom_value`). -/
theorem hP (n : Nat) (σ : Valuation) (w : N) (_ : OK G5Pair.pqN.ctx σ) :
    KicsLean.JointSem.semA σ (G5Pair.pqN.R.run n Supply.root) = .value w ↔ GB n σ ∧ RB n σ w := by
  show KicsLean.JointSem.semA σ (G5Pair.pqN.L n Supply.root) = _ ↔ _
  rw [pqN_shape n]
  -- Since step G7 the argument is the library's `guard_atom_value_n`, which the generator uses.
  exact Cleap.Bridge.PairEnvAtomMixed.guard_atom_value_n σ _ aP
    (KicsLean.BranchTerm.noAtom_hole (α := Cleap.Std.N.L) (.prog [1])) w

theorem outerY_reads (n : Nat) {σ : Valuation} (hσ : OK G5Pair.pqN.ctx σ) :
    ∀ u i, outerY u = some i → ((envP n σ).get u).num? = KicsLean.N.L.decode (σ i) := by
  intro u i h
  cases u with
  | here => cases h; exact Cleap.Bridge.PairEnvAtomMixed.scalar_read hσ (by decide)
  | there _ => cases h

theorem sG (n : Nat) (σ : Valuation) (hσ : OK G5Pair.pqN.ctx σ) (h : GB n σ) : Derives (envP n σ) ecP .one :=
  Cleap.Bridge.PairEnvAtomMixed.GSAm (α₁ := Cleap.Std.N.L) (α₂ := Cleap.Std.N.L)
    (E := envP n) (x := .there .here) hσ (by decide) rfl (outerY_reads n hσ) [.fst] _ postedP .le 0 h

theorem cG (n : Nat) (σ : Valuation) (hσ : OK G5Pair.pqN.ctx σ) (d : Derives (envP n σ) ecP .one) : GB n σ :=
  Cleap.Bridge.PairEnvAtomMixed.GCAm (α₁ := Cleap.Std.N.L) (α₂ := Cleap.Std.N.L)
    (E := envP n) (x := .there .here) hσ (by decide) rfl (outerY_reads n hσ) [.fst] _ postedP .le 0 d

theorem sR (n : Nat) (σ : Valuation) (w : N) (hσ : OK G5Pair.pqN.ctx σ) (h : RB n σ w) :
    Derives (envP n σ) eB (Faithful.enc w) :=
  Cleap.Bridge.PairEnvKit.FS.var (fun _ => rfl) σ w hσ h

theorem cR (n : Nat) (σ : Valuation) (w : N) (hσ : OK G5Pair.pqN.ctx σ)
    (d : Derives (envP n σ) eB (Faithful.enc w)) : RB n σ w :=
  Cleap.Bridge.PairEnvKit.FC.var (fun _ => rfl) σ w hσ d

theorem keepsB : Keeps G5Pair.pqN.ctx envP ecP eB GB RB := Cleap.Bridge.PairEnvJoint.Keeps.of cG cR

theorem graphSoundB : KicsLean.Graph.GraphSound graphB (CandRep G5Pair.pqN.ctx G5Pair.pqN.L scalarView) :=
  Cleap.Bridge.Graph.graphSound_of_readers_priv pubP_reads G5Pair.pqN.good G5Pair.pqN.typed hP sG sR

theorem graphCoversB : KicsLean.Graph.GraphCovers (Dom G5Pair.pqN.ctx (iface [0])) graphB
    (LateRep G5Pair.pqN.ctx defaultSchedule G5Pair.pqN.L scalarView) :=
  Cleap.Bridge.Graph.graphCovers_of_readers_ext pubP_reads defaultSchedule
    Cleap.Bridge.defaultSchedule_resource Cleap.Bridge.defaultSchedule_leaf G5Pair.pqN.R G5Pair.pqN.good G5Pair.pqN.typed
    G5Pair.pqN.keyCons G5Pair.pqN.legal G5Pair.pqN.bbranching hP
    (Cleap.Bridge.Graph.realises_priv (α' := Cleap.Std.N.L) pubP_reads (by decide) (by decide)
      ecP eB) keepsB

/-- **T2 (b), soundness**: wherever the pair is `(k, j)`, a represented number is in the user's
graph there. -/
theorem soundAtB (k j : Nat) (σ : Valuation) (v : Val .nat)
    (hp : pairAt σ [0] = .pair (Val.ofNat k) (Val.ofNat j)) (hr : CandRep G5Pair.pqN.ctx G5Pair.pqN.L scalarView σ v) :
    selGraph [⟨0, .pair .nat .nat⟩] bodyB (.pair (Val.ofNat k) (Val.ofNat j), ()) v :=
  Cleap.Bridge.Graph.soundAt_binders pubP_reads (Cleap.Bridge.Graph.pairBinders [0]) (fun _ => rfl)
    graphSoundB _ σ v (congrArg (·, ()) hp) hr

/-- **T2 (b), coverage** (`coversAt_pair`, a corollary of D2). -/
theorem coversAtB (k j : Nat) (v : Val .nat)
    (hg : selGraph [⟨0, .pair .nat .nat⟩] bodyB (.pair (Val.ofNat k) (Val.ofNat j), ()) v) :
    ∃ σ, Dom G5Pair.pqN.ctx (iface [0]) σ ∧ pairAt σ [0] = .pair (Val.ofNat k) (Val.ofNat j) ∧
      LateRep G5Pair.pqN.ctx defaultSchedule G5Pair.pqN.L scalarView σ v :=
  Cleap.Bridge.Graph.coversAt_pair pubP_reads (fun _ => rfl) (by decide) graphCoversB
    (Total.pair (Total.ofNat k) (Total.ofNat j)) v hg

/--
info: #compare_target Cleap.Bridge.G5Pair.pqN.graphSound against Cleap.Bridge.G6T2.B.graphSoundB:
  statement: definitionally equal (default transparency)
  library frontier: equal (18 constants)
  generated closure: no hand declaration
  axioms: [Quot.sound, propext]
-/
#guard_msgs in
#compare_target G5Pair.pqN.graphSound graphSoundB through Cleap.Bridge.G5Pair
/--
info: #compare_target Cleap.Bridge.G5Pair.pqN.graphCovers against Cleap.Bridge.G6T2.B.graphCoversB:
  statement: definitionally equal (default transparency)
  library frontier: equal (27 constants)
  generated closure: no hand declaration
  axioms: [Quot.sound, propext]
-/
#guard_msgs in
#compare_target G5Pair.pqN.graphCovers graphCoversB through Cleap.Bridge.G5Pair
/--
info: #compare_target Cleap.Bridge.G5Pair.pqN.soundAt against Cleap.Bridge.G6T2.B.soundAtB:
  statement: definitionally equal (default transparency)
  library frontier: equal (19 constants)
  generated closure: no hand declaration
  axioms: [Quot.sound, propext]
-/
#guard_msgs in
#compare_target G5Pair.pqN.soundAt soundAtB frontier_may_differ through Cleap.Bridge.G5Pair
/--
info: #compare_target Cleap.Bridge.G5Pair.pqN.coversAt against Cleap.Bridge.G6T2.B.coversAtB:
  statement: definitionally equal (default transparency)
  library frontier: differs; only generated: [And.left,
 And.right,
 Cleap.Bridge.Graph.coversAt_binders_dec,
 Exists.elim,
 trivial]; only hand: [Cleap.Bridge.Graph.coversAt_pair]
  generated closure: no hand declaration
  axioms: [Quot.sound, propext]
-/
#guard_msgs in
#compare_target G5Pair.pqN.coversAt coversAtB frontier_may_differ through Cleap.Bridge.G5Pair

/-- At `p = (3, 7)`, `y = 5` is a value (`3 ≤ 5`)... -/
theorem graph5 : selGraph [⟨0, .pair .nat .nat⟩] bodyB (.pair (Val.ofNat 3) (Val.ofNat 7), ()) (Val.ofNat 5) :=
  ⟨Total.ofNat 5, Derives.let_ (u := Val.ofNat 5) .free
    (.guard (Derives.let_ (u := Val.ofNat 3) (.fst (.var (.pair (Le.refl _) .bot))) (.atom rfl rfl))
      (.var (Le.refl _)))⟩

theorem covers5 : ∃ σ, Dom G5Pair.pqN.ctx (iface [0]) σ ∧ pairAt σ [0] = .pair (Val.ofNat 3) (Val.ofNat 7) ∧
    LateRep G5Pair.pqN.ctx defaultSchedule G5Pair.pqN.L scalarView σ (Val.ofNat 5) :=
  G5Pair.pqN.coversAt 3 7 _ graph5

/-- ... and `y = 2` is not (`3 ≤ 2` fails; `7`, the second field, is irrelevant). -/
theorem not_graph2 : ¬ selGraph [⟨0, .pair .nat .nat⟩] bodyB (.pair (Val.ofNat 3) (Val.ofNat 7), ()) (Val.ofNat 2) := by
  rintro ⟨-, hd⟩
  obtain ⟨w, -, hw⟩ := Derives.let_iff.mp hd
  rcases Derives.guard_iff.mp hw with h | ⟨hc, hr⟩
  · cases h
  · have hw1 : w = Val.ofNat 2 := ((Total.ofNat 2).le_eq (Derives.var_iff.mp hr)).symm
    subst hw1
    obtain ⟨z, hz, ha⟩ := Derives.let_iff.mp hc
    have hle : z ⊑ Val.ofNat 3 := by
      rcases Derives.fst_iff.mp hz with rfl | hz'
      · exact .bot
      · cases Derives.var_iff.mp hz' with | pair h₁ _ => exact h₁
    have ha' : Derives (.cons (Val.ofNat 3) (.cons (Val.ofNat 2)
        (Cleap.Bridge.Graph.Sel.extend [⟨0, .pair .nat .nat⟩] (.pair (Val.ofNat 3) (Val.ofNat 7), ()) .nil)))
        (.atom .le [(1, .here), (-1, .there .here)] 0) .one :=
      ha.env_mono (Cleap.Source.Env.Le.cons hle (fun _ _ => Le.refl _))
    rcases Derives.atom_iff.mp ha' with h | ⟨-, s, hs, ht⟩
    · cases h
    · rw [show Cleap.Source.linVal _ _ = some 1 from rfl] at hs
      cases hs
      exact absurd ht (by decide)

theorem refused2 (σ : Valuation) (hp : pairAt σ [0] = .pair (Val.ofNat 3) (Val.ofNat 7)) :
    ¬ CandRep G5Pair.pqN.ctx G5Pair.pqN.L scalarView σ (Val.ofNat 2) :=
  fun hr => not_graph2 (G5Pair.pqN.soundAt 3 7 σ _ hp hr)

end B

end

end Cleap.Bridge.G6T2

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.G6T2.A.coversAtA' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.G6T2.A.coversAtA
/--
info: 'Cleap.Bridge.G6T2.A.covers37' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.G6T2.A.covers37
/--
info: 'Cleap.Bridge.G6T2.A.refused17' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.G6T2.A.refused17
/--
info: 'Cleap.Bridge.G6T2.B.coversAtB' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.G6T2.B.coversAtB
/--
info: 'Cleap.Bridge.G6T2.B.covers5' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.G6T2.B.covers5
/--
info: 'Cleap.Bridge.G6T2.B.refused2' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.G6T2.B.refused2
