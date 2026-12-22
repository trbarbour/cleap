import Cleap.Bridge.GraphGenPair
-- These tests pin the long reports (step U1.3: the short mode is the default).
set_option cleap.messages.long true

/-!
# Cleap.Bridge.G1Query: one query, generated evidence, the graph theorem (step G1.3; T2, T4)

doc/TASK-G1.md G1.3, Y1–Y3, T2, T4. A client of the framework: it defines its own recursion and two
queries, asks for the pairing, the claims and the graph, and proves no lemma about the queries for
the graph theorems. The queries:

* `dblFree := let x : N := free; dbl x`, a recursive body (G1.3);
* `succFree := let x : N := free; let y : N := free; atom!(y = x + 1) &> y` (T2): one public root
  `x` and one private root `y`, constrained by the public one.

What is checked here:

* **G1.3, Y1.** The graph requests (since step G2: `#logic_graph q public x`, then
  `#logic_graph_sound q` and `#logic_graph_covers q`) emit the two halves at the public environment
  and the two statements of X3, each one application of its universal theorem to generated
  arguments. Since step G2 the closed halves `q.snd`, `q.cmpF` are derived from the open ones, so
  `#logic_pairing` is not run (A7 of doc/TASK-G2.md).
* **Y2.** The existing closed claims, `SourceSound` and `Covered` of the query's source term, follow
  from the graph by hiding the public assignment; they have the statements of the generated
  `q.sound` and `q.covered`.
* **T2.** The graph of `succFree` mentions the public root only: it is `v = x + 1` at the public
  root's value `x` (`succFree_graph`, a check of the reading, not used by any claim), and changing
  the private root, or any choice identifier, changes no statement (`succFree_private`).
* **T4.** A cut run (the schedule without nodes) gives no result at all; and no run of a positive
  request gives a negative answer, cut, unresolved or not (X8).
-/

open Cleap.Std (N)
open Cleap.Std.N
open KicsLean (Valuation ID GTerm Supply)
open KicsLean.Graph (GraphSound GraphCovers)
open Cleap.Bridge.Graph (srcGraph CandRep LateRep Dom iface)
open Cleap.Source (Val Total Derives)

namespace Cleap.Bridge.G1Query

/-- `2 * x`, by recursion. -/
@[logic] def dbl : N → N
  | .zero => N.zero
  | .succ x => N.succ (N.succ (dbl x))

/-- The query: `2 * free`, with `x` public. -/
@[logic] def dblFree : N := let x : N := free; dbl x

/--
info: #logic_graph Cleap.Bridge.G1Query.dblFree: 1 public binder(s), in source order (the order of the public environment):
  x: leading unknown 0, root [0]
private leading unknowns: []
names: read off the binders of `LogicSkel.Cleap.Bridge.G1Query.dblFree`, as the elaborator recorded them; positions and roots are checked by the kernel (`Cleap.Bridge.G1Query.dblFree.opened`, `Cleap.Bridge.G1Query.dblFree.pubsTyped`)
Cleap.Bridge.G1Query.dblFree.graph_iff: not generated: the body is not a guard of atoms over the public input with a result built from it (a recursion other than addition (`recNat` whose step is not the successor of the recursive result)); the claims stay over the source term
added: [Cleap.Bridge.G1Query.dblFree.pubs,
 Cleap.Bridge.G1Query.dblFree.sel,
 Cleap.Bridge.G1Query.dblFree.body,
 Cleap.Bridge.G1Query.dblFree.opened,
 Cleap.Bridge.G1Query.dblFree.graph,
 Cleap.Bridge.G1Query.dblFree.pubsTyped,
 Cleap.Bridge.G1Query.dblFree.pubsNodup,
 Cleap.Bridge.G1Query.dblFree.pub,
 Cleap.Bridge.G1Query.dblFree.pubTyped]
-/
#guard_msgs in
#logic_graph dblFree public x

/--
info: #logic_graph_sound Cleap.Bridge.G1Query.dblFree: public roots [[0]]
Cleap.Bridge.G1Query.dblFree.sndAt: 6 rule applications: Cleap.Bridge.PairRec.Snd.recNat ×1, Cleap.Bridge.PairSound.Snd.var ×2, Cleap.Bridge.PairSound.Snd.nzero ×1, Cleap.Bridge.PairSound.Snd.succ ×2
Cleap.Bridge.G1Query.dblFree.snd: derived from Cleap.Bridge.G1Query.dblFree.sndAt by the `let` rule (snd_of_openN)
added: [Cleap.Bridge.G1Query.dblFree.sndAt,
 Cleap.Bridge.G1Query.dblFree.graphSound,
 Cleap.Bridge.G1Query.dblFree.soundAt,
 Cleap.Bridge.G1Query.dblFree.snd]
-/
#guard_msgs in
#logic_graph_sound dblFree

/--
info: #logic_graph_covers Cleap.Bridge.G1Query.dblFree at Cleap.Bridge.defaultSchedule: public roots [[0]]
route: resource growth and the solver's progress along a leaf
Cleap.Bridge.G1Query.dblFree.cmpAt: 13 rule applications: Cleap.Bridge.PairRec.CmpF.recNat ×1, Cleap.Bridge.PairComplete.Cmp.var ×2, Cleap.Bridge.PairCompleteF.Cmp.toF ×2, Cleap.Bridge.PairComplete.Cmp.nzero ×1, Cleap.Bridge.PairComplete.Supp.zero ×1, Cleap.Bridge.PairRecGen.CmpF.succ ×2, Cleap.Bridge.PairComplete.Supp.succ ×2, KicsLean.N.L.Approx.succ ×2
Cleap.Bridge.G1Query.dblFree.cmpF: derived from Cleap.Bridge.G1Query.dblFree.cmpAt by the `let` rule (cmpF_of_openN; each public value completed at its own root)
added: [Cleap.Bridge.G1Query.dblFree.cmpAt,
 Cleap.Bridge.G1Query.dblFree.cmpF,
 Cleap.Bridge.G1Query.dblFree.graphCovers,
 Cleap.Bridge.G1Query.dblFree.coversAt]
-/
#guard_msgs in
#logic_graph_covers dblFree

/--
info: #logic_derive_claims Cleap.Bridge.G1Query.dblFree at Cleap.Bridge.defaultSchedule:
  Cleap.Bridge.G1Query.dblFree.certified: added, registered as `certified`
  Cleap.Bridge.G1Query.dblFree.sound: added, registered as `sound`
  Cleap.Bridge.G1Query.dblFree.covered: added, registered as `covered`
  Cleap.Bridge.G1Query.dblFree.correct: added
-/
#guard_msgs in
#logic_derive_claims dblFree

/-! ## G1.3, Y1: the two statements at their types -/

/-- **Y1, soundness**, generated: every value a candidate of any round represents at a valuation
agreeing with `ρ` on the public root is in the graph at `ρ`. -/
example : GraphSound dblFree.graph (CandRep dblFree.ctx dblFree.L Cleap.Bridge.scalarView) :=
  dblFree.graphSound

/-- **Y1, coverage**, generated, at the default schedule: every value in the graph at a public
assignment of the domain is represented late at a valuation of the domain agreeing with it. -/
example : GraphCovers (Dom dblFree.ctx (iface dblFree.pub)) dblFree.graph
    (LateRep dblFree.ctx Cleap.Bridge.defaultSchedule dblFree.L Cleap.Bridge.scalarView) :=
  dblFree.graphCovers

/-- The query's public root is the first root the translation allocated, `[0]`. -/
example : dblFree.pub = [0] := rfl

/-- The query's source term is `let x := free; q.body`. -/
example : source% dblFree = .let_ .free dblFree.body := rfl

/-! ## Y2: the closed claims, by hiding the public assignment -/

/-- **Y2**: source soundness of the closed term, from the graph. It is the generated claim's
statement. -/
theorem dblFree_sound_of_graph :
    Cleap.Bridge.SourceSound dblFree.ctx (source% dblFree) Cleap.Bridge.scalarView dblFree.L :=
  Cleap.Bridge.Graph.sourceSound_of_graphSound dblFree.graphSound

/-- **Y2**: coverage of the closed term, from the graph. It is the generated claim's statement. -/
theorem dblFree_covered_of_graph :
    Cleap.Bridge.Covered dblFree.ctx Cleap.Bridge.defaultSchedule (source% dblFree)
      Cleap.Bridge.scalarView dblFree.L :=
  Cleap.Bridge.Graph.covered_of_graphCovers dblFree.natOnly dblFree.pubTyped dblFree.graphCovers

-- The generated `dblFree.sound` and `dblFree.covered` have these statements. Which derivation
-- they use is checked by their dependencies, not by `rfl` between proofs (A8 of doc/TASK-G2.md):
-- `Cleap/Bridge/G2Query.lean`, B3.
example : Cleap.Bridge.SourceSound dblFree.ctx (source% dblFree) Cleap.Bridge.scalarView dblFree.L :=
  dblFree.sound

/-! ## T2: one public and one private root -/

/-- The successor of the public root, through a private root and an atom. -/
@[logic] def succFree : N := let x : N := free; let y : N := free; atom!(y = x + 1) &> y

/--
info: #logic_graph Cleap.Bridge.G1Query.succFree: 1 public binder(s), in source order (the order of the public environment):
  x: leading unknown 0, root [0]
private leading unknowns: [y (1)]
names: read off the binders of `LogicSkel.Cleap.Bridge.G1Query.succFree`, as the elaborator recorded them; positions and roots are checked by the kernel (`Cleap.Bridge.G1Query.succFree.opened`, `Cleap.Bridge.G1Query.succFree.pubsTyped`)
succFree.graph_iff: at the input x, the number v is in the graph exactly when v = x + 1 (on numbers: the private unknown is the result, removed by the one-point rule)
added: [Cleap.Bridge.G1Query.succFree.pubs,
 Cleap.Bridge.G1Query.succFree.sel,
 Cleap.Bridge.G1Query.succFree.body,
 Cleap.Bridge.G1Query.succFree.opened,
 Cleap.Bridge.G1Query.succFree.graph,
 Cleap.Bridge.G1Query.succFree.pubsTyped,
 Cleap.Bridge.G1Query.succFree.pubsNodup,
 Cleap.Bridge.G1Query.succFree.pub,
 Cleap.Bridge.G1Query.succFree.pubTyped,
 Cleap.Bridge.G1Query.succFree.graph_iff]
-/
#guard_msgs in
#logic_graph succFree public x

/--
info: #logic_graph_sound Cleap.Bridge.G1Query.succFree: public roots [[0]]
Cleap.Bridge.G1Query.succFree.sndAt: 7 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×1, Cleap.Bridge.PairSound.Snd.free ×1, Cleap.Bridge.PairSound.Snd.atom ×1, Cleap.Bridge.PairSound.OpsRel.cons ×2, Cleap.Bridge.PairSound.OpsRel.nil ×1, Cleap.Bridge.PairSound.Snd.var ×1
Cleap.Bridge.G1Query.succFree.snd: derived from Cleap.Bridge.G1Query.succFree.sndAt by the `let` rule (snd_of_openN)
added: [Cleap.Bridge.G1Query.succFree.sndAt,
 Cleap.Bridge.G1Query.succFree.graphSound,
 Cleap.Bridge.G1Query.succFree.soundAt,
 Cleap.Bridge.G1Query.succFree.snd,
 Cleap.Bridge.G1Query.succFree.soundAtRead]
-/
#guard_msgs in
#logic_graph_sound succFree

/--
info: #logic_graph_covers Cleap.Bridge.G1Query.succFree at Cleap.Bridge.defaultSchedule: public roots [[0]]
route: resource growth and the solver's progress along a leaf
Cleap.Bridge.G1Query.succFree.cmpAt: 7 rule applications: Cleap.Bridge.PairGenRules.CmpF.letC ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×2, Cleap.Bridge.PairComplete.Cmp.free ×1, Cleap.Bridge.PairComplete.Supp.hole ×1, Cleap.Bridge.PairRoute.CmpF.atom ×1, Cleap.Bridge.PairComplete.Cmp.var ×1
Cleap.Bridge.G1Query.succFree.cmpF: derived from Cleap.Bridge.G1Query.succFree.cmpAt by the `let` rule (cmpF_of_openN; each public value completed at its own root)
added: [Cleap.Bridge.G1Query.succFree.cmpAt,
 Cleap.Bridge.G1Query.succFree.cmpF,
 Cleap.Bridge.G1Query.succFree.graphCovers,
 Cleap.Bridge.G1Query.succFree.coversAt,
 Cleap.Bridge.G1Query.succFree.coversAtRead]
-/
#guard_msgs in
#logic_graph_covers succFree

/--
info: #logic_derive_claims Cleap.Bridge.G1Query.succFree at Cleap.Bridge.defaultSchedule:
  Cleap.Bridge.G1Query.succFree.certified: added, registered as `certified`
  Cleap.Bridge.G1Query.succFree.sound: added, registered as `sound`
  Cleap.Bridge.G1Query.succFree.covered: added, registered as `covered`
  Cleap.Bridge.G1Query.succFree.correct: added
-/
#guard_msgs in
#logic_derive_claims succFree

/-- The public root is `[0]`; the private root `y` is `[1]`, and the context types both. -/
example : succFree.pub = [0] := rfl
example : succFree.ctx [1] = some (.data .nat) := by decide

/-- **T2, the reading**: the graph of `succFree` at `ρ` is `v = x + 1`, where `x` is the value
`ρ` gives the public root. Nothing about the private root `y`. A check that the graph is the one
intended; no claim uses it. -/
theorem succFree_graph (ρ : Valuation) (v : Val .nat) :
    succFree.graph.graph ρ v ↔
      ∃ n, PVal.gval (ρ (.prog [0])) = Val.ofNat n ∧ v = Val.ofNat (n + 1) := by
  show Total v ∧ Derives (.cons (PVal.gval (ρ (.prog [0]))) .nil) (.let_ .free (.guard (.atom .eq [(1, .here), (-1, .there .here)] (-1)) (.var .here))) v ↔ _
  generalize PVal.gval (ρ (.prog [0])) = u
  constructor
  · rintro ⟨hv, hd⟩
    obtain ⟨w, -, hw⟩ := Cleap.Source.Derives.let_iff.mp hd
    rcases Cleap.Source.Derives.guard_iff.mp hw with rfl | ⟨hc, he⟩
    · exact absurd rfl hv.ne_bot
    obtain ⟨s, hs, ht⟩ := Cleap.Source.Derives.atom_one_iff.mp hc
    have hvw := hv.le_eq (Cleap.Source.Derives.var_iff.mp he)
    subst hvw
    simp only [Cleap.Source.linVal, Cleap.Source.Env.get] at hs
    split at hs <;> try cases hs
    rename_i a b ha hb
    cases hu : u.num? with
    | none => rw [hu] at hb; cases hb
    | some c =>
      rw [hu] at hb
      cases hb
      have he : (1 * (a : Int) + (-1 * (c : Int) + 0) + -1) = 0 := by
        simpa [Cleap.Source.Rel.test] using ht
      have hac : a = c + 1 := by omega
      exact ⟨c, PairSound.eq_ofNat_of_num? hu, by rw [PairSound.eq_ofNat_of_num? ha, hac]⟩
  · rintro ⟨n, rfl, rfl⟩
    refine ⟨Cleap.Source.Total.ofNat _, Cleap.Source.Derives.let_ (u := Val.ofNat (n + 1)) Cleap.Source.Derives.free
      (Cleap.Source.Derives.guard (Cleap.Source.Derives.atom (s := 1) ?_ ?_)
        (Cleap.Source.Derives.var (Cleap.Source.Le.refl _)))⟩
    · simp [Cleap.Source.linVal, Cleap.Source.Env.get, PairSound.num?_ofNat]
      omega
    · rfl

/-- The valuation `ρ` with the private root's ID set to `g`. -/
def setPriv (ρ : Valuation) (g : GTerm) : Valuation := fun i =>
  match i with
  | .prog [1] => g
  | _ => ρ i

/-- **T2, the private root**: setting the private root's value, or anything else outside the
public subtree, changes no statement of the graph (Y3), and so no instance of the two theorems. -/
theorem succFree_private (ρ : Valuation) (g : GTerm) (v : Val .nat) :
    succFree.graph.graph ρ v ↔ succFree.graph.graph (setPriv ρ g) v := by
  apply succFree.graph.graph_agree
  intro i hi
  have hr : KicsLean.NegProjection.rootOf i = [0] := List.mem_singleton.mp hi
  cases i with
  | prog p =>
    cases hr
    rfl
  | arg t j => rfl

/-- **T2**, through the soundness theorem: at any valuation that agrees with `ρ` on the public root,
whatever its private root and choices, a candidate represents only `x + 1`. -/
theorem succFree_represents (ρ σ : Valuation) (v : Val .nat)
    (hag : (iface succFree.pub).Agree ρ σ)
    (hr : CandRep succFree.ctx succFree.L Cleap.Bridge.scalarView σ v) :
    ∃ n, PVal.gval (ρ (.prog [0])) = Val.ofNat n ∧ v = Val.ofNat (n + 1) :=
  (succFree_graph ρ v).mp (succFree.graphSound ρ σ v hag hr)

/-! ## T4: a cut run gives no negative answer (X8) -/

/-- The results of the run at the schedule without nodes: none, at any index. A run cut by its
resources before any candidate. -/
theorem succFree_cut_empty (r : KicsLean.Graph.Result (Val .nat)) :
    ¬ Cleap.Bridge.Graph.candResults succFree.ctx
      (Cleap.Bridge.ISchedule.noNodes Cleap.Bridge.defaultSchedule) succFree.L
      Cleap.Bridge.scalarView r := by
  rintro ⟨slice, c, hc, -⟩
  rw [Cleap.Bridge.roundI_noNodes] at hc
  cases hc

/-- **T4 (X8)**: the cut run has no negative answer, and no positive one either: neither sign is
evidence. -/
theorem succFree_cut_noEvidence (v : Val .nat) (s : Bool) (ρ : Valuation) :
    ¬ KicsLean.NegProjection.Rel (Dom succFree.ctx (iface succFree.pub)) (iface succFree.pub)
      (KicsLean.Graph.answersAt true (Cleap.Bridge.Graph.candResults succFree.ctx
        (Cleap.Bridge.ISchedule.noNodes Cleap.Bridge.defaultSchedule) succFree.L
        Cleap.Bridge.scalarView) v) s ρ :=
  KicsLean.Graph.rel_of_gapped (fun r hr => absurd hr (succFree_cut_empty r)) v s ρ

/-- **X8** at every schedule: the results of a positive run, unresolved candidates included, give no
negative answer. -/
theorem succFree_noNeg (sch : KicsLean.ISchedule) (v : Val .nat) (ρ : Valuation) :
    ¬ KicsLean.NegProjection.Rel (Dom succFree.ctx (iface succFree.pub)) (iface succFree.pub)
      (KicsLean.Graph.answersAt true
        (Cleap.Bridge.Graph.candResults succFree.ctx sch succFree.L Cleap.Bridge.scalarView) v)
      false ρ :=
  KicsLean.Graph.rel_false_of_noNeg _ v ρ

/-! ## Y4 for the run: the projected evidence, sound and positively covering against the graph -/

/-- The run's results at the default schedule are sound against the graph (X9). -/
theorem succFree_resultsSound :
    KicsLean.Graph.ResultsSound (Dom succFree.ctx (iface succFree.pub)) succFree.graph
      (Cleap.Bridge.Graph.candResults succFree.ctx Cleap.Bridge.defaultSchedule succFree.L
        Cleap.Bridge.scalarView) :=
  Cleap.Bridge.Graph.resultsSound_of_graphSound rfl succFree.graphSound _

/-- The run's results cover the graph's positive part at every public valuation (X9): coverage
against the graph, not against the results' own relation. -/
theorem succFree_posCovers (v : Val .nat) :
    KicsLean.Graph.PosCovers (Dom succFree.ctx (iface succFree.pub)) succFree.graph
      (Cleap.Bridge.Graph.candResults succFree.ctx Cleap.Bridge.defaultSchedule succFree.L
        Cleap.Bridge.scalarView) v :=
  Cleap.Bridge.Graph.posCovers_of_graphCovers rfl succFree.graphCovers v

/-- The projected evidence of the run at `v`: sound against the graph. -/
theorem succFree_evidence_sound (v : Val .nat) :
    (KicsLean.Graph.projectGraph _ succFree.graph _ succFree_resultsSound v).Sound
      (succFree.graph.graph · v) :=
  KicsLean.Graph.projectGraph_sound succFree_resultsSound v

/-! ## Refusals of `#logic_graph` -/

/-- A query whose pairing and claims were not requested, and which has no graph. -/
@[logic] def g1none : N := let x : N := free; N.succ x

/-- A query whose pairing and claims were not requested. -/
@[logic] def g1bare : N := let x : N := free; N.succ x

-- No `public` clause: the closed request, every leading unknown private (step G11, Y2 of
-- doc/TASK-G11.md; before it this was refused).
/--
info: #logic_graph Cleap.Bridge.G1Query.g1bare: 0 public binder(s), in source order (the order of the public environment):
private leading unknowns: [x (0)]
names: read off the binders of `LogicSkel.Cleap.Bridge.G1Query.g1bare`, as the elaborator recorded them; positions and roots are checked by the kernel (`Cleap.Bridge.G1Query.g1bare.opened`, `Cleap.Bridge.G1Query.g1bare.pubsTyped`)
g1bare.graph_iff: the number v is in the graph exactly when 1 ≤ v (on numbers: the result is the private unknown plus 1, removed by the shift law; the lower bound 1 ≤ v is part of the graph)
added: [Cleap.Bridge.G1Query.g1bare.pubs,
 Cleap.Bridge.G1Query.g1bare.sel,
 Cleap.Bridge.G1Query.g1bare.body,
 Cleap.Bridge.G1Query.g1bare.opened,
 Cleap.Bridge.G1Query.g1bare.graph,
 Cleap.Bridge.G1Query.g1bare.pubsTyped,
 Cleap.Bridge.G1Query.g1bare.pubsNodup,
 Cleap.Bridge.G1Query.g1bare.graph_iff]
-/
#guard_msgs in
#logic_graph g1bare

/--
error: #logic_graph: `y` is not a leading unknown of `Cleap.Bridge.G1Query.g1bare` (a binder `let y := free` before anything else); its leading unknowns are [x]
-/
#guard_msgs in
#logic_graph g1bare public y

/--
error: #logic_graph_sound: missing [Cleap.Bridge.G1Query.g1none.pubs,
 Cleap.Bridge.G1Query.g1none.sel,
 Cleap.Bridge.G1Query.g1none.body,
 Cleap.Bridge.G1Query.g1none.opened,
 Cleap.Bridge.G1Query.g1none.graph,
 Cleap.Bridge.G1Query.g1none.pubsTyped,
 Cleap.Bridge.G1Query.g1none.pubsNodup]: run `#logic_graph Cleap.Bridge.G1Query.g1none public x` first
-/
#guard_msgs in
#logic_graph_sound g1none

-- A second request for the same query: nothing is overwritten.
/--
error: #logic_graph: `Cleap.Bridge.G1Query.dblFree.pubs` already exists; the generator does not overwrite or reuse it
-/
#guard_msgs in
#logic_graph dblFree public x

/-! ## Axioms (acceptance criterion 2) -/

/-- info: 'Cleap.Bridge.G1Query.dblFree.graphSound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms dblFree.graphSound
/-- info: 'Cleap.Bridge.G1Query.dblFree.graphCovers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms dblFree.graphCovers
/-- info: 'Cleap.Bridge.G1Query.succFree.graphSound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms succFree.graphSound
/-- info: 'Cleap.Bridge.G1Query.succFree.graphCovers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms succFree.graphCovers
/-- info: 'Cleap.Bridge.G1Query.succFree_posCovers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms succFree_posCovers

end Cleap.Bridge.G1Query
