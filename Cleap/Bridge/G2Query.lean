import Cleap.Bridge.G1Query
-- These tests pin the long reports (step U1.3: the short mode is the default).
set_option cleap.messages.long true

/-!
# Cleap.Bridge.G2Query: the public claim as the one the user reads (step G2; T1–T7, B1–B4)

doc/TASK-G2.md. A client of the framework, as `Cleap/Bridge/G1Query.lean` is: the queries are
`@[logic]` definitions, the evidence is requested with the three graph requests, and no lemma
about a query's program is proved by hand.

* **B1 (G2.1).** The user's theorem, generated for `dblFree` and `succFree`: `q.soundAt` and
  `q.coversAt`, over the input numeral `x` and the observed value `v` (`numGraph`).
* **T1 (A3).** Two admissible valuations with the same numeral at the public root and different
  IDs past its arity: they do not agree on the public subtree, and give the same answers.
* **T2, B2 (G2.2).** `succFree` with its two unknowns in the other order, and with its binders
  renamed: same named public binder, the same open term (so the same user graph). With the other
  binder named public: a different graph, and a theorem that it differs.
* **T3 (A5).** A body that never reads its public binder: graph, soundness and coverage.
* **T4 (A6).** Without leaf progress, coverage of a program that posts an atom is refused by name;
  the graph and soundness stand. (Since step G3 a program with no atom is covered there, with no
  solver premise: `Cleap/Bridge/G3Query.lean`, T5; this test's query therefore posts an atom.)
* **B3, A8 (G2.4).** The closed halves and the closed claims depend on the open evidence: checked
  on the declarations' dependencies, not by `rfl` between proofs.
* **T5–T7, B4 (G2.5).** Cuts reported as events beside the results: a witness beside a fuel cut,
  the run with no nodes, and the two causes.
* **T8.** `Cleap/Bridge/G1Mutant.lean` is unchanged by this step.
-/

open Cleap.Tests (N)
open Cleap.Std.N
open KicsLean (Valuation ID GTerm Supply)
open KicsLean.Graph (GraphSound GraphCovers CutCause CutEvent)
open Cleap.Bridge.Graph (srcGraph CandRep LateRep Dom iface numGraph canonAt)
open Cleap.Source (Val Total Derives)
open Cleap.Bridge.G1Query

namespace Cleap.Bridge.G2Query

/-! ## B1: the user's theorem, generated -/

/-- **B1, soundness, for `dblFree`**: at a valuation whose public root decodes to `x`, a candidate
represents only values of the user's graph at `x`. -/
example : ∀ (x : Nat) (σ : Valuation) (v : Val .nat),
    PVal.gval (σ (.prog dblFree.pub)) = Val.ofNat x →
    CandRep dblFree.ctx dblFree.L Cleap.Bridge.scalarView σ v → numGraph dblFree.body x v :=
  dblFree.soundAt

/-- **B1, coverage, for `dblFree`**: every value of the user's graph at `x` is represented late at
a valuation of the domain whose public root is the numeral `x`. -/
example : ∀ (x : Nat) (v : Val .nat), numGraph dblFree.body x v →
    ∃ σ, Dom dblFree.ctx (iface dblFree.pub) σ ∧ σ (.prog dblFree.pub) = Cleap.Tests.AtomSurface.gn x ∧
      LateRep dblFree.ctx Cleap.Bridge.defaultSchedule dblFree.L Cleap.Bridge.scalarView σ v :=
  dblFree.coversAt

/-- At input `2`, `succFree` observes `3`. -/
theorem succFree_two : numGraph succFree.body 2 (Val.ofNat 3) :=
  (Cleap.Bridge.Graph.srcGraph_iff_numGraph (ρ := canonAt [0] 2) (p := [0])
      (by rw [Cleap.Bridge.Graph.canonAt_root, Cleap.Bridge.Graph.gval_numeral]) _).mp
    ((G1Query.succFree_graph (canonAt [0] 2) _).mpr
      ⟨2, by rw [Cleap.Bridge.Graph.canonAt_root, Cleap.Bridge.Graph.gval_numeral], rfl⟩)

/-- **B1 for `succFree`, read as a user would**: the input `2` and the output `3` are represented
together, late, by one valuation whose public root is the numeral `2`. -/
theorem succFree_two_three : ∃ σ, Dom succFree.ctx (iface succFree.pub) σ ∧
    σ (.prog succFree.pub) = Cleap.Tests.AtomSurface.gn 2 ∧
    LateRep succFree.ctx Cleap.Bridge.defaultSchedule succFree.L Cleap.Bridge.scalarView σ (Val.ofNat 3) :=
  succFree.coversAt 2 _ succFree_two

/-- **B1, soundness, for `succFree`**: wherever the public root decodes to `x`, only `x + 1` is
represented, whatever the private root holds. -/
theorem succFree_only_succ (x : Nat) (σ : Valuation) (v : Val .nat)
    (hx : PVal.gval (σ (.prog succFree.pub)) = Val.ofNat x)
    (hr : CandRep succFree.ctx succFree.L Cleap.Bridge.scalarView σ v) : v = Val.ofNat (x + 1) := by
  have h := succFree.soundAt x σ v hx hr
  obtain ⟨n, hn, rfl⟩ := (G1Query.succFree_graph (canonAt [0] x) v).mp
    ((Cleap.Bridge.Graph.srcGraph_iff_numGraph (ρ := canonAt [0] x) (p := [0])
      (by rw [Cleap.Bridge.Graph.canonAt_root, Cleap.Bridge.Graph.gval_numeral]) v).mpr h)
  rw [Cleap.Bridge.Graph.canonAt_root, Cleap.Bridge.Graph.gval_numeral] at hn
  rw [Cleap.Source.Val.ofNat_injective hn]

/-! ## T1 (A3): the IDs past the root's arity are not part of the question -/

/-- The canonical valuation of `2` at `succFree`'s public root. -/
def σ₁ : Valuation := canonAt [0] 2

/-- The same, with the ID `arg 1 (prog [0])` (past the arity of a successor) holding another
term. -/
def σ₂ : Valuation := fun i => if i = .arg 1 (.prog [0]) then .app 7 [] else σ₁ i

theorem σ₁_admissible : KicsLean.Admissible succFree.ctx σ₁ :=
  (Cleap.Bridge.Graph.canonAt_dom succFree.natOnly succFree.pubTyped (iface [0]) 2).1

theorem σ₂_admissible : KicsLean.Admissible succFree.ctx σ₂ := by
  refine ⟨fun i t h => ?_, fun i s hs => ?_⟩
  · by_cases hi : i = .arg 1 (.prog [0])
    · subst hi
      simp [σ₂, KicsLean.GTerm.arity] at h
    · have h' : t < (σ₁ i).arity := by simpa [σ₂, hi] using h
      by_cases ht : ID.arg t i = .arg 1 (.prog [0])
      · cases ht
        rw [σ₁, Cleap.Bridge.Graph.canonAt_root] at h'
        exact absurd h' (by decide)
      · simp only [σ₂, hi, ht, if_false]
        exact σ₁_admissible.1 i t h'
  · by_cases hi : i = .arg 1 (.prog [0])
    · subst hi
      have hp : succFree.ctx [0] = some (.data .nat) := succFree.pubTyped
      simp [KicsLean.typeCodeOf, hp, KicsLean.TypeCode.field] at hs
    · simp only [σ₂, hi, if_false]
      exact σ₁_admissible.2 i s hs

/-- **T1.** The two valuations hold the same numeral at the public root and do not agree on the
public subtree; the graph at the two is the same, and the user's soundness gives both the same
answers, those at `2`. -/
theorem t1_same_answers :
    σ₁ (.prog [0]) = σ₂ (.prog [0]) ∧ ¬ (iface succFree.pub).Agree σ₁ σ₂ ∧
      (∀ v, srcGraph succFree.body succFree.pub σ₁ v ↔ srcGraph succFree.body succFree.pub σ₂ v) ∧
      ∀ v, (CandRep succFree.ctx succFree.L Cleap.Bridge.scalarView σ₁ v ∨
          CandRep succFree.ctx succFree.L Cleap.Bridge.scalarView σ₂ v) → numGraph succFree.body 2 v := by
  have h0 : σ₁ (.prog [0]) = σ₂ (.prog [0]) := rfl
  have hx : PVal.gval (σ₁ (.prog [0])) = Val.ofNat 2 := by
    rw [σ₁, Cleap.Bridge.Graph.canonAt_root, Cleap.Bridge.Graph.gval_numeral]
  refine ⟨h0, fun hag => ?_, Cleap.Bridge.Graph.srcGraph_root h0, ?_⟩
  · have h := hag (.arg 1 (.prog [0])) (List.Mem.head _)
    simp only [σ₂, if_true] at h
    revert h
    decide
  · rintro v (h | h)
    · exact succFree.soundAt 2 σ₁ v hx h
    · exact succFree.soundAt 2 σ₂ v (h0 ▸ hx) h

/-! ## T2, B2: the public binder by name, not by position -/

/-- `succFree` with its two unknowns in the other order. -/
@[logic] def succFreeSw : N := let y : N := free; let x : N := free; atom!(y = x + 1) &> y

/--
info: #logic_graph Cleap.Bridge.G2Query.succFreeSw: 1 public binder(s), in source order (the order of the public environment):
  x: leading unknown 1, root [1]
private leading unknowns: [y (0)]
names: read off the binders of `LogicSkel.Cleap.Bridge.G2Query.succFreeSw`, as the elaborator recorded them; positions and roots are checked by the kernel (`Cleap.Bridge.G2Query.succFreeSw.opened`, `Cleap.Bridge.G2Query.succFreeSw.pubsTyped`)
succFreeSw.graph_iff: at the input x, the number v is in the graph exactly when v = x + 1 (on numbers: the private unknown is the result, removed by the one-point rule)
added: [Cleap.Bridge.G2Query.succFreeSw.pubs,
 Cleap.Bridge.G2Query.succFreeSw.sel,
 Cleap.Bridge.G2Query.succFreeSw.body,
 Cleap.Bridge.G2Query.succFreeSw.opened,
 Cleap.Bridge.G2Query.succFreeSw.graph,
 Cleap.Bridge.G2Query.succFreeSw.pubsTyped,
 Cleap.Bridge.G2Query.succFreeSw.pubsNodup,
 Cleap.Bridge.G2Query.succFreeSw.pub,
 Cleap.Bridge.G2Query.succFreeSw.pubTyped,
 Cleap.Bridge.G2Query.succFreeSw.graph_iff]
-/
#guard_msgs in
#logic_graph succFreeSw public x

/--
info: #logic_graph_sound Cleap.Bridge.G2Query.succFreeSw: public roots [[1]]
Cleap.Bridge.G2Query.succFreeSw.sndAt: 7 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×1, Cleap.Bridge.PairSound.Snd.free ×1, Cleap.Bridge.PairSound.Snd.atom ×1, Cleap.Bridge.PairSound.OpsRel.cons ×2, Cleap.Bridge.PairSound.OpsRel.nil ×1, Cleap.Bridge.PairSound.Snd.var ×1
Cleap.Bridge.G2Query.succFreeSw.snd: derived from Cleap.Bridge.G2Query.succFreeSw.sndAt by the `let` rule (snd_of_openN)
added: [Cleap.Bridge.G2Query.succFreeSw.sndAt,
 Cleap.Bridge.G2Query.succFreeSw.graphSound,
 Cleap.Bridge.G2Query.succFreeSw.soundAt,
 Cleap.Bridge.G2Query.succFreeSw.snd,
 Cleap.Bridge.G2Query.succFreeSw.soundAtRead]
-/
#guard_msgs in
#logic_graph_sound succFreeSw

/--
info: #logic_graph_covers Cleap.Bridge.G2Query.succFreeSw at Cleap.Bridge.defaultSchedule: public roots [[1]]
route: resource growth and the solver's progress along a leaf
Cleap.Bridge.G2Query.succFreeSw.cmpAt: 7 rule applications: Cleap.Bridge.PairGenRules.CmpF.letC ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×2, Cleap.Bridge.PairComplete.Cmp.free ×1, Cleap.Bridge.PairComplete.Supp.hole ×1, Cleap.Bridge.PairRoute.CmpF.atom ×1, Cleap.Bridge.PairComplete.Cmp.var ×1
Cleap.Bridge.G2Query.succFreeSw.cmpF: derived from Cleap.Bridge.G2Query.succFreeSw.cmpAt by the `let` rule (cmpF_of_openN; each public value completed at its own root)
added: [Cleap.Bridge.G2Query.succFreeSw.cmpAt,
 Cleap.Bridge.G2Query.succFreeSw.cmpF,
 Cleap.Bridge.G2Query.succFreeSw.graphCovers,
 Cleap.Bridge.G2Query.succFreeSw.coversAt,
 Cleap.Bridge.G2Query.succFreeSw.coversAtRead]
-/
#guard_msgs in
#logic_graph_covers succFreeSw

/-- **T2.** Reordered, the same named public binder gives the same open term, so the same user
graph and the same statements of `soundAt` and `coversAt`; only the root the translation allocated
moved (`[1]`, after `y`'s `[0]`). -/
example : succFreeSw.body = succFree.body := rfl
example : succFreeSw.pub = [1] := rfl
theorem t2_same_graph (x : Nat) (v : Val .nat) :
    numGraph succFreeSw.body x v ↔ numGraph succFree.body x v := Iff.rfl

/-- `succFree` with its binders renamed. -/
@[logic] def succFreeRn : N := let a : N := free; let b : N := free; atom!(b = a + 1) &> b

/--
info: #logic_graph Cleap.Bridge.G2Query.succFreeRn: 1 public binder(s), in source order (the order of the public environment):
  a: leading unknown 0, root [0]
private leading unknowns: [b (1)]
names: read off the binders of `LogicSkel.Cleap.Bridge.G2Query.succFreeRn`, as the elaborator recorded them; positions and roots are checked by the kernel (`Cleap.Bridge.G2Query.succFreeRn.opened`, `Cleap.Bridge.G2Query.succFreeRn.pubsTyped`)
succFreeRn.graph_iff: at the input a, the number v is in the graph exactly when v = a + 1 (on numbers: the private unknown is the result, removed by the one-point rule)
added: [Cleap.Bridge.G2Query.succFreeRn.pubs,
 Cleap.Bridge.G2Query.succFreeRn.sel,
 Cleap.Bridge.G2Query.succFreeRn.body,
 Cleap.Bridge.G2Query.succFreeRn.opened,
 Cleap.Bridge.G2Query.succFreeRn.graph,
 Cleap.Bridge.G2Query.succFreeRn.pubsTyped,
 Cleap.Bridge.G2Query.succFreeRn.pubsNodup,
 Cleap.Bridge.G2Query.succFreeRn.pub,
 Cleap.Bridge.G2Query.succFreeRn.pubTyped,
 Cleap.Bridge.G2Query.succFreeRn.graph_iff]
-/
#guard_msgs in
#logic_graph succFreeRn public a

/-- **T2, renaming.** The source term has no binder names: the same open term. -/
example : succFreeRn.body = succFree.body := rfl

/-- `succFree` with the other binder to be named public. -/
@[logic] def succFreeY : N := let x : N := free; let y : N := free; atom!(y = x + 1) &> y

/--
info: #logic_graph Cleap.Bridge.G2Query.succFreeY: 1 public binder(s), in source order (the order of the public environment):
  y: leading unknown 1, root [1]
private leading unknowns: [x (0)]
names: read off the binders of `LogicSkel.Cleap.Bridge.G2Query.succFreeY`, as the elaborator recorded them; positions and roots are checked by the kernel (`Cleap.Bridge.G2Query.succFreeY.opened`, `Cleap.Bridge.G2Query.succFreeY.pubsTyped`)
succFreeY.graph_iff: at the input y, the result v is in the graph exactly when 1 ≤ y ∧ v = Val.ofNat y (the private unknown is fixed by a guard, solved as x + 1 = y, and substituted; the premise 1 ≤ y says that the substituted term is a number)
added: [Cleap.Bridge.G2Query.succFreeY.pubs,
 Cleap.Bridge.G2Query.succFreeY.sel,
 Cleap.Bridge.G2Query.succFreeY.body,
 Cleap.Bridge.G2Query.succFreeY.opened,
 Cleap.Bridge.G2Query.succFreeY.graph,
 Cleap.Bridge.G2Query.succFreeY.pubsTyped,
 Cleap.Bridge.G2Query.succFreeY.pubsNodup,
 Cleap.Bridge.G2Query.succFreeY.pub,
 Cleap.Bridge.G2Query.succFreeY.pubTyped,
 Cleap.Bridge.G2Query.succFreeY.graph_iff]
-/
#guard_msgs in
#logic_graph succFreeY public y

/-- With `y` public the result is `y` itself, so the input `0` has no output `1`. -/
theorem succFreeY_zero : ¬ numGraph succFreeY.body 0 (Val.ofNat 1) := by
  rintro ⟨hv, hd⟩
  obtain ⟨w, -, hw⟩ := Cleap.Source.Derives.let_iff.mp hd
  rcases Cleap.Source.Derives.guard_iff.mp hw with h | ⟨-, he⟩
  · exact hv.ne_bot h
  · have h := hv.le_eq (Cleap.Source.Derives.var_iff.mp he)
    cases h

/-- With `x` public, the input `0` has the output `1`. -/
theorem succFree_zero : numGraph succFree.body 0 (Val.ofNat 1) :=
  (Cleap.Bridge.Graph.srcGraph_iff_numGraph (ρ := canonAt [0] 0) (p := [0])
      (by rw [Cleap.Bridge.Graph.canonAt_root, Cleap.Bridge.Graph.gval_numeral]) _).mp
    ((G1Query.succFree_graph (canonAt [0] 0) _).mpr
      ⟨0, by rw [Cleap.Bridge.Graph.canonAt_root, Cleap.Bridge.Graph.gval_numeral], rfl⟩)

/-- **T2, the other binder.** Naming `y` public asks a different question. -/
theorem t2_other_binder_differs :
    ¬ ∀ x v, numGraph succFreeY.body x v ↔ numGraph succFree.body x v :=
  fun h => succFreeY_zero ((h 0 _).mpr succFree_zero)

/-! ## T3 (A5): a public binder the body never reads -/

set_option linter.unusedVariables false in
/-- A constant body. -/
@[logic] def constQ : N := let x : N := free; N.succ N.zero

/--
info: #logic_graph Cleap.Bridge.G2Query.constQ: 1 public binder(s), in source order (the order of the public environment):
  x: leading unknown 0, root [0] (not read by the program: an unconstrained input; root from allocation)
private leading unknowns: []
names: read off the binders of `LogicSkel.Cleap.Bridge.G2Query.constQ`, as the elaborator recorded them; positions and roots are checked by the kernel (`Cleap.Bridge.G2Query.constQ.opened`, `Cleap.Bridge.G2Query.constQ.pubsTyped`)
constQ.graph_iff: at the input x, the result v is in the graph exactly when v = Val.ofNat 1
added: [Cleap.Bridge.G2Query.constQ.pubs,
 Cleap.Bridge.G2Query.constQ.sel,
 Cleap.Bridge.G2Query.constQ.body,
 Cleap.Bridge.G2Query.constQ.opened,
 Cleap.Bridge.G2Query.constQ.graph,
 Cleap.Bridge.G2Query.constQ.pubsTyped,
 Cleap.Bridge.G2Query.constQ.pubsNodup,
 Cleap.Bridge.G2Query.constQ.pub,
 Cleap.Bridge.G2Query.constQ.pubTyped,
 Cleap.Bridge.G2Query.constQ.graph_iff]
-/
#guard_msgs in
#logic_graph constQ public x

/--
info: #logic_graph_sound Cleap.Bridge.G2Query.constQ: public roots [[0]]
Cleap.Bridge.G2Query.constQ.sndAt: 2 rule applications: Cleap.Bridge.PairSound.Snd.succ ×1, Cleap.Bridge.PairSound.Snd.nzero ×1
Cleap.Bridge.G2Query.constQ.snd: derived from Cleap.Bridge.G2Query.constQ.sndAt by the `let` rule (snd_of_openN)
added: [Cleap.Bridge.G2Query.constQ.sndAt,
 Cleap.Bridge.G2Query.constQ.graphSound,
 Cleap.Bridge.G2Query.constQ.soundAt,
 Cleap.Bridge.G2Query.constQ.snd,
 Cleap.Bridge.G2Query.constQ.soundAtRead]
-/
#guard_msgs in
#logic_graph_sound constQ

/--
info: #logic_graph_covers Cleap.Bridge.G2Query.constQ at Cleap.Bridge.defaultSchedule: public roots [[0]]
route: resource growth and the solver's progress along a leaf
Cleap.Bridge.G2Query.constQ.cmpAt: 3 rule applications: Cleap.Bridge.PairRecGen.CmpF.succ ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×1, Cleap.Bridge.PairComplete.Cmp.nzero ×1
Cleap.Bridge.G2Query.constQ.cmpF: derived from Cleap.Bridge.G2Query.constQ.cmpAt by the `let` rule (cmpF_of_openN; each public value completed at its own root)
added: [Cleap.Bridge.G2Query.constQ.cmpAt,
 Cleap.Bridge.G2Query.constQ.cmpF,
 Cleap.Bridge.G2Query.constQ.graphCovers,
 Cleap.Bridge.G2Query.constQ.coversAt,
 Cleap.Bridge.G2Query.constQ.coversAtRead]
-/
#guard_msgs in
#logic_graph_covers constQ

/--
info: #logic_derive_claims Cleap.Bridge.G2Query.constQ at Cleap.Bridge.defaultSchedule:
  Cleap.Bridge.G2Query.constQ.certified: added, registered as `certified`
  Cleap.Bridge.G2Query.constQ.sound: added, registered as `sound`
  Cleap.Bridge.G2Query.constQ.covered: added, registered as `covered`
  Cleap.Bridge.G2Query.constQ.correct: added
-/
#guard_msgs in
#logic_derive_claims constQ

/-- **T3.** The graph is constant in the unconstrained input. -/
theorem t3_constant (x y : Nat) (v : Val .nat) : numGraph constQ.body x v ↔ numGraph constQ.body y v := by
  show (Total v ∧ Derives _ (.succ .nzero) v) ↔ (Total v ∧ Derives _ (.succ .nzero) v)
  simp only [Cleap.Source.Derives.succ_iff, Cleap.Source.Derives.nzero_iff]

/-- **T3**, through the generated coverage: at every input the output `1` is represented. -/
theorem t3_covers (x : Nat) : ∃ σ, Dom constQ.ctx (iface constQ.pub) σ ∧
    σ (.prog constQ.pub) = Cleap.Tests.AtomSurface.gn x ∧
    LateRep constQ.ctx Cleap.Bridge.defaultSchedule constQ.L Cleap.Bridge.scalarView σ (Val.ofNat 1) :=
  constQ.coversAt x _ ⟨Cleap.Source.Total.ofNat 1,
    Derives.succ Derives.nzero⟩

/-! ## T4 (A6): coverage refused without leaf progress; the graph and soundness stand -/

/-- The default schedule, with only resource growth registered. -/
def noLeafSched : KicsLean.ISchedule :=
  ⟨fun j => Cleap.Bridge.defaultSchedule.stage j, Cleap.Bridge.defaultSchedule.solver⟩

@[logic_schedule_fact]
theorem noLeafSched_resource : Cleap.Bridge.ResourceProgress noLeafSched :=
  Cleap.Bridge.defaultSchedule_resource

/-- A query for T4: it posts an atom, so it needs the solver's progress. -/
@[logic] def leafQ : N := let x : N := free; let y : N := free; atom!(y = x + 1) &> y

/--
info: #logic_graph Cleap.Bridge.G2Query.leafQ: 1 public binder(s), in source order (the order of the public environment):
  x: leading unknown 0, root [0]
private leading unknowns: [y (1)]
names: read off the binders of `LogicSkel.Cleap.Bridge.G2Query.leafQ`, as the elaborator recorded them; positions and roots are checked by the kernel (`Cleap.Bridge.G2Query.leafQ.opened`, `Cleap.Bridge.G2Query.leafQ.pubsTyped`)
leafQ.graph_iff: at the input x, the number v is in the graph exactly when v = x + 1 (on numbers: the private unknown is the result, removed by the one-point rule)
added: [Cleap.Bridge.G2Query.leafQ.pubs,
 Cleap.Bridge.G2Query.leafQ.sel,
 Cleap.Bridge.G2Query.leafQ.body,
 Cleap.Bridge.G2Query.leafQ.opened,
 Cleap.Bridge.G2Query.leafQ.graph,
 Cleap.Bridge.G2Query.leafQ.pubsTyped,
 Cleap.Bridge.G2Query.leafQ.pubsNodup,
 Cleap.Bridge.G2Query.leafQ.pub,
 Cleap.Bridge.G2Query.leafQ.pubTyped,
 Cleap.Bridge.G2Query.leafQ.graph_iff]
-/
#guard_msgs in
#logic_graph leafQ public x

/--
info: #logic_graph_sound Cleap.Bridge.G2Query.leafQ: public roots [[0]]
Cleap.Bridge.G2Query.leafQ.sndAt: 7 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×1, Cleap.Bridge.PairSound.Snd.free ×1, Cleap.Bridge.PairSound.Snd.atom ×1, Cleap.Bridge.PairSound.OpsRel.cons ×2, Cleap.Bridge.PairSound.OpsRel.nil ×1, Cleap.Bridge.PairSound.Snd.var ×1
Cleap.Bridge.G2Query.leafQ.snd: derived from Cleap.Bridge.G2Query.leafQ.sndAt by the `let` rule (snd_of_openN)
added: [Cleap.Bridge.G2Query.leafQ.sndAt,
 Cleap.Bridge.G2Query.leafQ.graphSound,
 Cleap.Bridge.G2Query.leafQ.soundAt,
 Cleap.Bridge.G2Query.leafQ.snd,
 Cleap.Bridge.G2Query.leafQ.soundAtRead]
-/
#guard_msgs in
#logic_graph_sound leafQ

/--
error: #logic_graph_covers: the schedule `Cleap.Bridge.G2Query.noLeafSched` has no registered progress of its solver along a leaf (`@[logic_schedule_fact]`), and the program is not proved free of atoms: the reader classifies the program as joint (`Cleap.Bridge.G2Query.leafQ.L` may post an atom). Coverage is refused; the graph and its soundness do not need it
-/
#guard_msgs in
#logic_graph_covers leafQ at noLeafSched

/-- **T4.** The graph and its soundness are there; no coverage was emitted. -/
example : GraphSound leafQ.graph (CandRep leafQ.ctx leafQ.L Cleap.Bridge.scalarView) := leafQ.graphSound

/--
error: Unknown identifier `leafQ.cmpAt`
-/
#guard_msgs in
#check leafQ.cmpAt

/-! ## B3, A8: the closed halves and claims from the open evidence, by their dependencies -/

open Lean in
/-- The constants among `cs` that the value of `d` uses directly. -/
def directDeps (d : Name) (cs : List Name) : MetaM (List Name) := do
  let some v := (← getConstInfo d).value? | throwError "no value"
  let used := v.getUsedConstants
  return cs.filter used.contains

open Lean in
/-- The origin a declaration's generator recorded. -/
def originOf (d : Name) : MetaM String := return Cleap.Meta.declOriginText (← getEnv) d

/--
info: [`Cleap.Bridge.G1Query.dblFree.sndAt, `Cleap.Bridge.G1Query.dblFree.opened]
-/
#guard_msgs in
#eval directDeps ``dblFree.snd [``dblFree.sndAt, ``dblFree.opened]

/--
info: [`Cleap.Bridge.G1Query.dblFree.cmpAt, `Cleap.Bridge.G1Query.dblFree.opened, `Cleap.Bridge.G1Query.dblFree.pubsNodup,
  `Cleap.Bridge.G1Query.dblFree.pubsTyped]
-/
#guard_msgs in
#eval directDeps ``dblFree.cmpF
  [``dblFree.cmpAt, ``dblFree.opened, ``dblFree.pubsNodup, ``dblFree.pubsTyped]

/--
info: [`Cleap.Bridge.G1Query.dblFree.snd]
-/
#guard_msgs in
#eval directDeps ``dblFree.sound [``dblFree.snd]

/--
info: [`Cleap.Bridge.G1Query.dblFree.cmpF]
-/
#guard_msgs in
#eval directDeps ``dblFree.covered [``dblFree.cmpF]

/--
info: ("generated by `#logic_graph_sound`", "generated by `#logic_graph_covers`")
-/
#guard_msgs in
#eval show Lean.Meta.MetaM (String × String) from do return (← originOf ``dblFree.snd, ← originOf ``dblFree.cmpF)

/-! ## T5–T7, B4: cuts as events -/

/-- The default schedule with fuel `1` and room for 64 nodes: the recursion of `dblFree` runs out
of fuel before the node budget. -/
def fuelSched : KicsLean.ISchedule :=
  ⟨fun j => { Cleap.Bridge.defaultSchedule.stage j with nodes := 64, fuel := 1 },
    Cleap.Bridge.defaultSchedule.solver⟩

/-- Round 0 of `dblFree` at `fuelSched`: one witnessed candidate (`x = 0`), and a fuel cut (the
sibling `x = succ _` recurs past the fuel). -/
theorem t5_labels :
    (KicsLean.roundI dblFree.ctx 0 fuelSched dblFree.L 0).candidates.map (·.label) =
      [.witnessed []] := by
  decide +kernel

theorem t5_fuel : (KicsLean.roundI dblFree.ctx 0 fuelSched dblFree.L 0).flags.narrowingCut = true := by
  decide +kernel

/-- **T5.** A witnessed sibling and a cut sibling: the witness is a full answer of the round's
report; the report carries the fuel cut; the round is not exhaustive, so no absence theorem
applies; and no negative answer follows. -/
theorem t5 (v : Val .nat) :
    (∃ a, KicsLean.Graph.answersAt true
      (Cleap.Bridge.Graph.roundReport dblFree.ctx 0 fuelSched dblFree.L Cleap.Bridge.scalarView 0).results v a) ∧
    ⟨.fuel, 0, none⟩ ∈
      (Cleap.Bridge.Graph.roundReport dblFree.ctx 0 fuelSched dblFree.L Cleap.Bridge.scalarView 0).cuts ∧
    (KicsLean.roundI dblFree.ctx 0 fuelSched dblFree.L 0).exhaustive = false ∧
    ∀ ρ, ¬ KicsLean.NegProjection.Rel (Dom dblFree.ctx (iface dblFree.pub)) (iface dblFree.pub)
      (KicsLean.Graph.answersAt true
        (Cleap.Bridge.Graph.roundReport dblFree.ctx 0 fuelSched dblFree.L Cleap.Bridge.scalarView 0).results v)
      false ρ := by
  have hm := Cleap.Bridge.Graph.fuel_mem_roundCuts (j := 0) t5_fuel
  refine ⟨?_, hm, Cleap.Bridge.Graph.not_exhaustive_of_cut hm, fun ρ => KicsLean.Graph.RoundReport.noNeg _ v ρ⟩
  obtain ⟨c, hcs, hl⟩ := List.map_eq_singleton_iff.mp t5_labels
  exact ⟨_, Cleap.Bridge.Graph.roundReport_witness (by rw [hcs]; exact List.mem_singleton_self c) hl v⟩

/-- **T6.** The run with no nodes: no result at all, and a visible budget cut. The graph is not
empty there (`succFree` at `0` observes `1`), so the empty run says nothing about it. -/
theorem t6 :
    (∀ r, ¬ (Cleap.Bridge.Graph.roundReport succFree.ctx 0
      (Cleap.Bridge.ISchedule.noNodes Cleap.Bridge.defaultSchedule) succFree.L
      Cleap.Bridge.scalarView 0).results r) ∧
    ⟨.budget, 0, none⟩ ∈ (Cleap.Bridge.Graph.roundReport succFree.ctx 0
      (Cleap.Bridge.ISchedule.noNodes Cleap.Bridge.defaultSchedule) succFree.L
      Cleap.Bridge.scalarView 0).cuts ∧
    numGraph succFree.body 0 (Val.ofNat 1) := by
  refine ⟨?_, Cleap.Bridge.Graph.budget_mem_roundCuts (by decide +kernel), succFree_zero⟩
  rintro r ⟨-, c, hc, -⟩
  rw [Cleap.Bridge.roundI_noNodes] at hc
  cases hc

/-- **T7.** Fuel exhaustion and a budget cut are two causes: the round of T5 reports only a fuel
cut, the run with no nodes only a budget cut. -/
theorem t7_fuel : Cleap.Bridge.Graph.roundCuts 0 (KicsLean.roundI dblFree.ctx 0 fuelSched dblFree.L 0) =
    [⟨.fuel, 0, none⟩] := by
  decide +kernel

theorem t7_budget : Cleap.Bridge.Graph.roundCuts 0 (KicsLean.roundI dblFree.ctx 0
    (Cleap.Bridge.ISchedule.noNodes Cleap.Bridge.defaultSchedule) dblFree.L 0) =
    [⟨.budget, 0, none⟩] := by
  decide +kernel

theorem t7_differ : (CutCause.fuel : CutCause) ≠ .budget := by decide

/-! ## Axioms (acceptance criterion 2) -/

/--
info: 'Cleap.Bridge.G1Query.dblFree.soundAt' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms dblFree.soundAt
/--
info: 'Cleap.Bridge.G1Query.dblFree.coversAt' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms dblFree.coversAt
/--
info: 'Cleap.Bridge.G1Query.dblFree.sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms dblFree.sound
/--
info: 'Cleap.Bridge.G1Query.dblFree.covered' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms dblFree.covered
/--
info: 'Cleap.Bridge.G2Query.succFreeSw.coversAt' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms succFreeSw.coversAt
/--
info: 'Cleap.Bridge.G2Query.constQ.correct' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms constQ.correct
/--
info: 'Cleap.Bridge.G2Query.t1_same_answers' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms t1_same_answers
/--
info: 'Cleap.Bridge.G2Query.t2_other_binder_differs' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms t2_other_binder_differs
/--
info: 'Cleap.Bridge.G2Query.t5' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms t5
/--
info: 'Cleap.Bridge.G2Query.t6' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms t6

end Cleap.Bridge.G2Query
