import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.PairEnvAtomMixed
import Cleap.Bridge.TargetCompare
-- These tests pin the long reports (step U1.3: the short mode is the default).
set_option cleap.messages.long true

/-!
# Cleap.Bridge.G5Pair: a private unknown beside a public pair (step G5.4; B3)

doc/TASK-G5.md G5.0, G5.4, B3; Fable's ruling on G5 (ii, iii). The query
`pq := let p : N × N := free; let y : N := free; atom!(p.1 ≤ y) &> (y, y)`, `p` public and `y`
private: at the input `(k, j)` its graph holds the outputs `(m, m)` for every `m ≥ k`.

* **G5.0** (history). Before step G7 the elaborator refused `… &> (p.1, y)`, and
  `#logic_pair_source` refused `pq` (an atom on a second variable) and a number result. Since step
  G7.2 (doc/TASK-G7.md) `pq` and `pqN` are generated end to end (one operand representation; the
  joint graph route); `(p.1, y)` was refused by name until step G8.1 (`Cleap.Bridge.G8Tests`).
* **The shape** (a disagreement with the brief, recorded): the result `(y, y)` reads the private
  unknown as E6 asks; `(p.1, y)` would need projections in results (V14 §3 item 2).
* **B3, by hand: H1's references only** (G7 acceptance criterion 1). The hand parts below come from
  the library theorems: the readers from the mixed atom reader (`Cleap.Bridge.PairEnvAtomMixed`) and
  the result rules of `PairEnvKit`; the extension from `realises_priv` (E2); soundness from
  `graphSound_of_readers_priv` (E4) and coverage from `graphCovers_of_readers_ext` (E3, E5).
  `#compare_target` checks each generated statement against its hand target.
* **Asymmetric data** at `p = (2, 7)`: `(2, 2)` and `(3, 3)` are covered (a reader of `p.2` would
  refuse `(3, 3)`), `(1, 1)` is not in the graph.
-/

open Cleap.Std (N)
open Cleap.Std.N
open KicsLean (Valuation Supply LinAtom)
open KicsLean.NegProjection (Interface Public)
open Cleap.Source (Val Total Derives Le Env Tm)
open Cleap.Bridge.Graph (selGraph CandRep LateRep Dom iface pairAt EnvReads envQuery OpenAt)
open Cleap.Bridge.PairEnvKit (Real HoleScalar extE)
open Cleap.Bridge.PairEnvAtom (Proj letProj)
open Cleap.Bridge.PairEnvJoint (Keeps)
open Cleap.Bridge.PairFrame (OK)
open Cleap.Bridge (scalarView defaultSchedule Faithful)

namespace Cleap.Bridge.G5Pair

/-! ## G5.0: what the pair route refused

Until step G8.1 `… &> (p.1, y)` (`pqProj`) was refused here with P11's message ("projection is an
atom operand only"). Since step G8.1 a projection of a variable bound directly to `free`, as a field
of a constructor in a result, lifts to the owner's open projection `Prod.L.fstO`, and the query is
generated end to end in `Cleap.Bridge.G8Tests` (C1 of doc/TASK-G8.md). -/

/-- **The query of G5.4.** -/
@[logic] def pq : N × N := let p : N × N := free; let y : N := free; atom!(p.1 ≤ y) &> (y, y)

-- Since step G7.2 the joint route reads the atom on a projection and a scalar binder (one operand
-- representation, H3), and the graph requests take the joint route (one public pair, one private
-- scalar): everything below the hand parts is generated.
/--
info: Cleap.Bridge.G5Pair.pq.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.G5Pair.pq.guard_shape; realisation: binding 1: free, the pair hole on [0], binding 2: free, the hole on [1]
guard: an atom of 2 terms (field 0, the number on [1]; fields of the pair on [0]) (GSAm, GCAm; keeps the realisation)
result: keeps the realisation
registered as `source`
-/
#guard_msgs in
#logic_pair_source pq
/--
info: #logic_graph Cleap.Bridge.G5Pair.pq: 1 public binder(s), in source order (step G7; the joint route): p (leading unknown 0, the pair hole on [0], read by `pairAt`)
private binder: one, the number hole on [1] (realised by the extension rule, `realises_priv`)
readers: the joint readers of `#logic_pair_source`, keyed by `Cleap.Bridge.G5Pair.pq.guard_shape`; the environment reads only the public roots (`Cleap.Bridge.G5Pair.pq.envReads`)
pq.graph_iff: at the input p₁, p₂, the result v is in the graph exactly when ∃ y, p₁ ≤ y ∧ v = Val.pair (Val.ofNat y) (Val.ofNat y) (the existential form: the private unknown is not the result, so it stays quantified)
added: [Cleap.Bridge.G5Pair.pq.sel,
 Cleap.Bridge.G5Pair.pq.body,
 Cleap.Bridge.G5Pair.pq.opened,
 Cleap.Bridge.G5Pair.pq.iface,
 Cleap.Bridge.G5Pair.pq.env,
 Cleap.Bridge.G5Pair.pq.envReads,
 Cleap.Bridge.G5Pair.pq.graph,
 Cleap.Bridge.G5Pair.pq.pubTyped,
 Cleap.Bridge.G5Pair.pq.graph_iff]
-/
#guard_msgs in
#logic_graph pq public p
/--
info: #logic_graph_sound Cleap.Bridge.G5Pair.pq: the joint route, 1 public binder(s); one application of `Cleap.Bridge.Graph.graphSound_of_readers_priv` to the joint readers; the user's statement by D2 (`soundAt_binders`)
  pq.soundAtRead: the same, read through pq.graph_iff
  the closed soundness is `Cleap.Bridge.G5Pair.pq.sourceA` (a private binder: no closed claim from the graph)
added: [Cleap.Bridge.G5Pair.pq.graphSound, Cleap.Bridge.G5Pair.pq.soundAt, Cleap.Bridge.G5Pair.pq.soundAtRead]
-/
#guard_msgs in
#logic_graph_sound pq
/--
info: #logic_graph_covers Cleap.Bridge.G5Pair.pq at Cleap.Bridge.defaultSchedule: the joint route, 1 public binder(s); one application of `Cleap.Bridge.Graph.graphCovers_of_readers_ext` to the joint readers, which keep the valuation (`Keeps`), with the extension `realises_priv` (`PubExt`: agreement, earlier observations, the domain at the end), from the schedule facts `Cleap.Bridge.defaultSchedule_resource` and `Cleap.Bridge.defaultSchedule_leaf`; the user's statement by D2 (`coversAt_binders_dec`)
  pq.coversAtRead: the same, read through pq.graph_iff
  the closed coverage is `Cleap.Bridge.G5Pair.pq.sourceA` (a private binder: no closed claim from the graph)
added: [Cleap.Bridge.G5Pair.pq.graphCovers, Cleap.Bridge.G5Pair.pq.coversAt, Cleap.Bridge.G5Pair.pq.coversAtRead]
-/
#guard_msgs in
#logic_graph_covers pq

@[logic] def pqN : N := let p : N × N := free; let y : N := free; atom!(p.1 ≤ y) &> y

-- Since step G7 (Fable's ruling B) a number guard of an atom is read too (a number result).
/--
info: Cleap.Bridge.G5Pair.pqN.sourceA: one application of `Cleap.Bridge.PairEnvJoint.SourceLevelA.env_rule2` (joint); key: Cleap.Bridge.G5Pair.pqN.guard_shape; realisation: binding 1: free, the pair hole on [0], binding 2: free, the hole on [1]
guard: an atom of 2 terms (field 0, the number on [1]; fields of the pair on [0]) (GSAm, GCAm; keeps the realisation)
result: keeps the realisation
registered as `source`
-/
#guard_msgs in
#logic_pair_source pqN

/-! ## B3: the parts, by hand (H1's reference only)

**Kept as the hand target of step G7's comparison (H1), not used by any claim**: the generated
`pq.graphSound`, `pq.graphCovers`, `pq.soundAt`, `pq.coversAt` above are compared with these below
(`#compare_target`), and the data tests use the generated statements. -/

/-- The realisation of the public binding: the pair hole on root `[0]`. -/
def Rp : Real (Cleap.Bridge.PairEnv.Binds.nil.snoc (.free : Tm [] (.pair .nat .nat))) :=
  Real.free (α := Prod.L Cleap.Std.N.L Cleap.Std.N.L) Real.nil [0]

/-- The public environment. -/
def pubP : Nat → Valuation → Env [.pair .nat .nat] := fun _ => Rp.env

theorem pubP_reads : EnvReads (iface [0]) pubP := Cleap.Bridge.Graph.envReads_real Rp (by decide)

/-- The whole environment: `y`, the number hole on root `[1]`, over the public one. -/
abbrev envP (n : Nat) : Valuation → Env [.nat, .pair .nat .nat] :=
  extE Cleap.Std.N.L [1] (pubP n)

/-- The guard `let z := p.1; atom (z - y ≤ 0)` and the result `(y, y)`, under `p` and `y`. -/
def ecP : Tm [.nat, .pair .nat .nat] .bit :=
  letProj [.fst] (.there .here) (.atom .le [(1, .here), (-1, .there .here)] 0)
def eP : Tm [.nat, .pair .nat .nat] (.pair .nat .nat) := .pair (.var .here) (.var .here)

/-- The open term at the public pair. -/
def bodyP : Tm [.pair .nat .nat] (.pair .nat .nat) := .let_ .free (.guard ecP eP)

example : source% pq = .let_ .free bodyP := rfl

theorem openedP : OpenAt [⟨0, .pair .nat .nat⟩] (source% pq) bodyP :=
  OpenAt.pub (OpenAt.done _)

/-- **The graph** of `pq` with `p` public. -/
def graphP : KicsLean.Graph.Query (Val (.pair .nat .nat)) :=
  envQuery (iface [0]) pubP pubP_reads bodyP

/-- The posted atom: field 0 of the pair on `[0]`, minus the number on `[1]`, at most 0. -/
def aP : LinAtom := ⟨[(.arg 0 (.prog [0]), 1), (.prog [1], -1)], 0, .le⟩

/-- The result's target: the pair of `y`'s hole, twice. -/
def TP : Prod.L Cleap.Std.N.L Cleap.Std.N.L :=
  Prod.L.mk (Cleap.Std.N.L.hole (.prog [1])) (Cleap.Std.N.L.hole (.prog [1]))

/-- The key equation (as `#logic_pair_source` emits it for a query it reads). -/
theorem pq_shape (n : Nat) :
    pq.L n Supply.root = Prod.L.guard (Cleap.Supply.site 2 Supply.root).id (.atom aP) TP := by
  cases n <;> rfl

/-- The readers. -/
def GP (_ : Nat) (σ : Valuation) : Prop := aP.truth σ = true
def RP (_ : Nat) (σ : Valuation) (w : N × N) : Prop := KicsLean.Instance σ TP w

theorem naTP : KicsLean.BranchTerm.NoAtom TP :=
  Cleap.Std.ProdBranch.NoAtom.mk (KicsLean.BranchTerm.noAtom_hole _) (KicsLean.BranchTerm.noAtom_hole _)

theorem hP (n : Nat) (σ : Valuation) (w : N × N) (_ : OK pq.ctx σ) :
    KicsLean.JointSem.semA σ (pq.R.run n Supply.root) = .value w ↔ GP n σ ∧ RP n σ w := by
  show KicsLean.JointSem.semA σ (pq.L n Supply.root) = _ ↔ _
  rw [pq_shape n]
  exact Cleap.Bridge.PairEnvAtom.guard_atom_value σ _ aP naTP w

/-- The outer number variable `y` posts its root. -/
def outerY : Cleap.Source.Var [.nat, .pair .nat .nat] .nat → Option KicsLean.ID
  | .here => some (.prog [1])
  | .there _ => none

theorem outerY_reads (n : Nat) {σ : Valuation} (hσ : OK pq.ctx σ) :
    ∀ u i, outerY u = some i → ((envP n σ).get u).num? = KicsLean.N.L.decode (σ i) := by
  intro u i h
  cases u with
  | here => cases h; exact Cleap.Bridge.PairEnvAtomMixed.scalar_read hσ (by decide)
  | there _ => cases h

theorem postedP :
    Cleap.Bridge.PairEnvAtomMixed.postedTermsM [0] outerY [.fst] [(1, .here), (-1, .there .here)] =
      some aP.terms := rfl

theorem sG (n : Nat) (σ : Valuation) (hσ : OK pq.ctx σ) (h : GP n σ) :
    Derives (envP n σ) ecP .one :=
  Cleap.Bridge.PairEnvAtomMixed.GSAm (α₁ := Cleap.Std.N.L) (α₂ := Cleap.Std.N.L)
    (E := envP n) (x := .there .here) hσ (by decide) rfl (outerY_reads n hσ) [.fst] _ postedP .le 0 h

theorem cG (n : Nat) (σ : Valuation) (hσ : OK pq.ctx σ) (d : Derives (envP n σ) ecP .one) :
    GP n σ :=
  Cleap.Bridge.PairEnvAtomMixed.GCAm (α₁ := Cleap.Std.N.L) (α₂ := Cleap.Std.N.L)
    (E := envP n) (x := .there .here) hσ (by decide) rfl (outerY_reads n hσ) [.fst] _ postedP .le 0 d

theorem sR (n : Nat) (σ : Valuation) (w : N × N) (hσ : OK pq.ctx σ) (h : RP n σ w) :
    Derives (envP n σ) eP (Faithful.enc w) :=
  Cleap.Bridge.PairEnvKit.FS.pair (Cleap.Bridge.PairEnvKit.FS.var fun _ => rfl)
    (Cleap.Bridge.PairEnvKit.FS.var fun _ => rfl) σ w hσ h

theorem cR (n : Nat) (σ : Valuation) (w : N × N) (hσ : OK pq.ctx σ)
    (d : Derives (envP n σ) eP (Faithful.enc w)) : RP n σ w :=
  Cleap.Bridge.PairEnvKit.FC.pair (Cleap.Bridge.PairEnvKit.FC.var fun _ => rfl)
    (Cleap.Bridge.PairEnvKit.FC.var fun _ => rfl) σ w hσ d

theorem keepsP : Keeps pq.ctx envP ecP eP GP RP := Cleap.Bridge.PairEnvJoint.Keeps.of cG cR

/-! ## B3: soundness and coverage -/

/-- **E4, soundness.** -/
theorem graphSoundP : KicsLean.Graph.GraphSound graphP (CandRep pq.ctx pq.L scalarView) :=
  Cleap.Bridge.Graph.graphSound_of_readers_priv pubP_reads pq.good pq.typed hP sG sR

/-- **G5.4, coverage**: the extension of `realises_priv` (E2) and the readers that keep the
valuation, at the default schedule. -/
theorem graphCoversP : KicsLean.Graph.GraphCovers (Dom pq.ctx (iface [0])) graphP
    (LateRep pq.ctx defaultSchedule pq.L scalarView) :=
  Cleap.Bridge.Graph.graphCovers_of_readers_ext pubP_reads defaultSchedule
    Cleap.Bridge.defaultSchedule_resource Cleap.Bridge.defaultSchedule_leaf pq.R pq.good pq.typed
    pq.keyCons pq.legal pq.bbranching hP
    (Cleap.Bridge.Graph.realises_priv (α' := Cleap.Std.N.L) pubP_reads (by decide) (by decide)
      ecP eP) keepsP

/-- The selection: the public pair, leading unknown 0. -/
abbrev selP : Cleap.Bridge.Graph.Sel := [⟨0, .pair .nat .nat⟩]

/-- **B3, soundness over the decoded input**: wherever the public pair is `(k, j)`, a represented
value is in the user's graph at `(k, j)`. -/
theorem soundAtP : ∀ (k j : Nat) (σ : Valuation) v,
    pairAt σ [0] = .pair (Val.ofNat k) (Val.ofNat j) → CandRep pq.ctx pq.L scalarView σ v →
      selGraph selP bodyP (.pair (Val.ofNat k) (Val.ofNat j), ()) v :=
  fun _ _ σ v h => Cleap.Bridge.Graph.soundAt_env pubP_reads (s := selP)
    (dec := fun σ => (pairAt σ [0], ())) (fun _ => rfl) graphSoundP _ σ v (congrArg (·, ()) h)

/-- **B3, coverage over the decoded input**: every value of the user's graph at `(k, j)` is
represented late at a valuation of the domain whose public pair is `(k, j)`. -/
theorem coversAtP : ∀ (k j : Nat) v, selGraph selP bodyP (.pair (Val.ofNat k) (Val.ofNat j), ()) v →
    ∃ σ, Dom pq.ctx (iface [0]) σ ∧ pairAt σ [0] = .pair (Val.ofNat k) (Val.ofNat j) ∧
      LateRep pq.ctx defaultSchedule pq.L scalarView σ v :=
  fun k j v hg => Exists.elim
    (Cleap.Bridge.Graph.coversAt_env pubP_reads (s := selP) (dec := fun σ => (pairAt σ [0], ()))
      (fun _ => rfl) (Cleap.Bridge.Graph.dec_agree pubP_reads (fun σ => pairAt σ [0]) (fun _ => rfl))
      graphCoversP
      (Cleap.Bridge.Graph.dom_of_total Rp (by decide) (by decide) _ (fun σ => pairAt σ [0])
        (fun _ => rfl) (Total.pair (Total.ofNat k) (Total.ofNat j)))
      v hg)
    (fun σ h => ⟨σ, h.1, congrArg Prod.fst h.2.1, h.2.2⟩)

/-! ## H1: the generated statements against the hand targets -/

/--
info: #compare_target Cleap.Bridge.G5Pair.pq.graphSound against Cleap.Bridge.G5Pair.graphSoundP:
  statement: definitionally equal (default transparency)
  library frontier: equal (19 constants)
  generated closure: no hand declaration
  axioms: [Quot.sound, propext]
-/
#guard_msgs in
#compare_target pq.graphSound graphSoundP
/--
info: #compare_target Cleap.Bridge.G5Pair.pq.graphCovers against Cleap.Bridge.G5Pair.graphCoversP:
  statement: definitionally equal (default transparency)
  library frontier: equal (30 constants)
  generated closure: no hand declaration
  axioms: [Quot.sound, propext]
-/
#guard_msgs in
#compare_target pq.graphCovers graphCoversP
/--
info: #compare_target Cleap.Bridge.G5Pair.pq.soundAt against Cleap.Bridge.G5Pair.soundAtP:
  statement: definitionally equal (default transparency)
  library frontier: differs; only generated: [Cleap.Bridge.Graph.soundAt_binders]; only hand: [Cleap.Bridge.Graph.soundAt_env]
  generated closure: no hand declaration
  axioms: [Quot.sound, propext]
-/
#guard_msgs in
#compare_target pq.soundAt soundAtP frontier_may_differ
/--
info: #compare_target Cleap.Bridge.G5Pair.pq.coversAt against Cleap.Bridge.G5Pair.coversAtP:
  statement: definitionally equal (default transparency)
  library frontier: differs; only generated: [Cleap.Bridge.Graph.coversAt_binders_dec,
 trivial]; only hand: [Cleap.Bridge.Graph.coversAt_env, Cleap.Bridge.Graph.dec_agree, Cleap.Bridge.Graph.dom_of_total]
  generated closure: no hand declaration
  axioms: [Quot.sound, propext]
-/
#guard_msgs in
#compare_target pq.coversAt coversAtP frontier_may_differ

/-! ## Asymmetric data: `p = (2, 7)`, on the generated statements -/

abbrev in27 : Val (.pair .nat .nat) := .pair (Val.ofNat 2) (Val.ofNat 7)

theorem graph27_2 : selGraph selP bodyP (in27, ()) (.pair (Val.ofNat 2) (Val.ofNat 2)) :=
  ⟨Total.pair (Total.ofNat 2) (Total.ofNat 2), Derives.let_ (u := Val.ofNat 2) .free
    (.guard (Derives.let_ (u := Val.ofNat 2) (.fst (.var (.pair (Le.refl _) .bot))) (.atom rfl rfl))
      (.pair (.var (Le.refl _)) (.var (Le.refl _))))⟩

theorem graph27_3 : selGraph selP bodyP (in27, ()) (.pair (Val.ofNat 3) (Val.ofNat 3)) :=
  ⟨Total.pair (Total.ofNat 3) (Total.ofNat 3), Derives.let_ (u := Val.ofNat 3) .free
    (.guard (Derives.let_ (u := Val.ofNat 2) (.fst (.var (.pair (Le.refl _) .bot))) (.atom rfl rfl))
      (.pair (.var (Le.refl _)) (.var (Le.refl _))))⟩

/-- `(2, 2)` and `(3, 3)` are in the graph at `(2, 7)`, so they are covered. -/
theorem covers22 : ∃ σ, Dom pq.ctx (iface [0]) σ ∧ pairAt σ [0] = in27 ∧
    LateRep pq.ctx defaultSchedule pq.L scalarView σ (.pair (Val.ofNat 2) (Val.ofNat 2)) :=
  pq.coversAt 2 7 _ graph27_2

theorem covers33 : ∃ σ, Dom pq.ctx (iface [0]) σ ∧ pairAt σ [0] = in27 ∧
    LateRep pq.ctx defaultSchedule pq.L scalarView σ (.pair (Val.ofNat 3) (Val.ofNat 3)) :=
  pq.coversAt 2 7 _ graph27_3

/-- `(1, 1)` is not in the graph at `(2, 7)`: so wherever the public pair is `(2, 7)`, it is not
represented. -/
theorem not_graph11 : ¬ selGraph selP bodyP (in27, ()) (.pair (Val.ofNat 1) (Val.ofNat 1)) := by
  rintro ⟨-, hd⟩
  obtain ⟨w, -, hw⟩ := Derives.let_iff.mp hd
  rcases Derives.guard_iff.mp hw with h | ⟨hc, hr⟩
  · cases h
  · obtain ⟨h₁, -⟩ := Derives.pair_pair_iff.mp hr
    have hw1 : w = Val.ofNat 1 := ((Total.ofNat 1).le_eq (Derives.var_iff.mp h₁)).symm
    subst hw1
    obtain ⟨z, hz, ha⟩ := Derives.let_iff.mp hc
    have hle : z ⊑ Val.ofNat 2 := by
      rcases Derives.fst_iff.mp hz with rfl | hz'
      · exact .bot
      · cases Derives.var_iff.mp hz' with | pair h₁ _ => exact h₁
    have ha' : Derives (.cons (Val.ofNat 2) (.cons (Val.ofNat 1) (Cleap.Bridge.Graph.Sel.extend selP (in27, ()) .nil)))
        (.atom .le [(1, .here), (-1, .there .here)] 0) .one :=
      ha.env_mono (Cleap.Source.Env.Le.cons hle (fun _ _ => Le.refl _))
    rcases Derives.atom_iff.mp ha' with h | ⟨-, s, hs, ht⟩
    · cases h
    · rw [show Cleap.Source.linVal _ _ = some 1 from rfl] at hs
      cases hs
      exact absurd ht (by decide)

theorem refused11 (σ : Valuation) (h : pairAt σ [0] = in27) :
    ¬ CandRep pq.ctx pq.L scalarView σ (.pair (Val.ofNat 1) (Val.ofNat 1)) :=
  fun hr => not_graph11 (pq.soundAt 2 7 σ _ h hr)

end Cleap.Bridge.G5Pair

/-! ## Axioms (acceptance criterion 1) -/

/--
info: 'Cleap.Bridge.G5Pair.graphSoundP' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.G5Pair.graphSoundP
/--
info: 'Cleap.Bridge.G5Pair.graphCoversP' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.G5Pair.graphCoversP
/--
info: 'Cleap.Bridge.G5Pair.soundAtP' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.G5Pair.soundAtP
/--
info: 'Cleap.Bridge.G5Pair.coversAtP' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.G5Pair.coversAtP
/--
info: 'Cleap.Bridge.G5Pair.covers33' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.G5Pair.covers33
/--
info: 'Cleap.Bridge.G5Pair.refused11' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.G5Pair.refused11
