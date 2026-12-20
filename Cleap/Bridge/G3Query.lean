import Cleap.Bridge.G2Query
-- These tests pin the long reports (step U1.3: the short mode is the default).
set_option cleap.messages.long true

/-!
# Cleap.Bridge.G3Query: which binders are public, as data; several named inputs (step G3; T1–T6)

doc/TASK-G3.md. A client of the framework, as `Cleap/Bridge/G1Query.lean` and
`Cleap/Bridge/G2Query.lean` are: the queries are `@[logic]` definitions, the evidence comes from the
three graph requests, and no lemma about a query's program is proved by hand. Facts about the
user's graph at concrete inputs are proved here from the source semantics.

* **T1 (A2).** `rel`: two number inputs `x` and `y`, a private unknown `w` between them, and a
  relation that is not symmetric (`x + 1 ≤ y`). The user's theorems `rel.soundAt` and
  `rel.coversAt` take the inputs by their source names, in source order (S5); the graph holds at
  `(0, 1)` and is empty at `(1, 0)`.
* **S6.** The private unknown moved before or after the public ones: the same open term.
* **T2 (S1, S3).** A mutant selection that moves only `x`'s index (to the private unknown `w`) and
  keeps the name `x`: the kernel refuses the old open term at the moved selection, and both evidence
  requests refuse the selection against the skeleton.
* **T3 (S2).** A selection whose opening is proved through a helper theorem, not by the generator's
  constructor spine: both requests accept it, at the same selection and roots.
* **T4 (S7).** The two public binders swapped in source order: the proved permutation of the
  environment (`Fixed.exch_iff`), and the two graphs differ at the concrete pair `(0, 1)`, so a
  silent swap of coordinates would be wrong.
* **T5 (A4, A5).** `const2` reads only one of its two inputs: the unread one takes its root from
  allocation (S8), and the graph does not depend on it. It posts no atom, so it is covered at a
  schedule with no solver premise (S9); `rel`, which posts atoms, is refused there (the negative
  control: the solver premise stays).
* **T6.** `Cleap/Bridge/G1Mutant.lean` is unchanged by this step; G1's and G2's statements are the
  one-input forms (`snd_of_open` etc. are derived from the `N` forms in `Cleap/Bridge/Graph.lean`,
  and the user's theorems `soundAt`/`coversAt` keep their statements).
-/

open Cleap.Tests (N)
open Cleap.Std.N
open KicsLean (Valuation)
open Cleap.Source (Val Total Derives Le)
open Cleap.Bridge.Graph (selGraph OpenAt Fixed CandRep LateRep Dom ifaceN numGraph)

namespace Cleap.Bridge.G3Query

/-! ## T1 (A2): two inputs, a private unknown between them, a relation that is not symmetric -/

/-- `w = x + y` where `x + 1 ≤ y`; `x` and `y` public, `w` private. -/
@[logic] def rel : N := let x : N := free; let w : N := free; let y : N := free;
  atom!(x + 1 ≤ y) &> atom!(w = x + y) &> w

/--
info: #logic_graph Cleap.Bridge.G3Query.rel: 2 public binder(s), in source order (the order of the public environment):
  x: leading unknown 0, root [0]
  y: leading unknown 2, root [2]
private leading unknowns: [w (1)]
names: read off the binders of `LogicSkel.Cleap.Bridge.G3Query.rel`, as the elaborator recorded them; positions and roots are checked by the kernel (`Cleap.Bridge.G3Query.rel.opened`, `Cleap.Bridge.G3Query.rel.pubsTyped`)
rel.graph_iff: at the input x, y, the number v is in the graph exactly when x + 1 ≤ y ∧ v = x + y (on numbers: the private unknown is the result, removed by the one-point rule)
added: [Cleap.Bridge.G3Query.rel.pubs,
 Cleap.Bridge.G3Query.rel.sel,
 Cleap.Bridge.G3Query.rel.body,
 Cleap.Bridge.G3Query.rel.opened,
 Cleap.Bridge.G3Query.rel.graph,
 Cleap.Bridge.G3Query.rel.pubsTyped,
 Cleap.Bridge.G3Query.rel.pubsNodup,
 Cleap.Bridge.G3Query.rel.graph_iff]
-/
#guard_msgs in
#logic_graph rel public x y

/--
info: #logic_graph_sound Cleap.Bridge.G3Query.rel: public roots [[0], [2]]
Cleap.Bridge.G3Query.rel.sndAt: 12 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×1, Cleap.Bridge.PairSound.Snd.free ×1, Cleap.Bridge.PairSound.Snd.atom ×2, Cleap.Bridge.PairSound.OpsRel.cons ×5, Cleap.Bridge.PairSound.OpsRel.nil ×2, Cleap.Bridge.PairSound.Snd.var ×1
Cleap.Bridge.G3Query.rel.snd: derived from Cleap.Bridge.G3Query.rel.sndAt by the `let` rule (snd_of_openN)
added: [Cleap.Bridge.G3Query.rel.sndAt,
 Cleap.Bridge.G3Query.rel.graphSound,
 Cleap.Bridge.G3Query.rel.soundAt,
 Cleap.Bridge.G3Query.rel.snd,
 Cleap.Bridge.G3Query.rel.soundAtRead]
-/
#guard_msgs in
#logic_graph_sound rel

/--
info: #logic_graph_covers Cleap.Bridge.G3Query.rel at Cleap.Bridge.defaultSchedule: public roots [[0], [2]]
route: resource growth and the solver's progress along a leaf
Cleap.Bridge.G3Query.rel.cmpAt: 8 rule applications: Cleap.Bridge.PairGenRules.CmpF.letC ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×2, Cleap.Bridge.PairComplete.Cmp.free ×1, Cleap.Bridge.PairComplete.Supp.hole ×1, Cleap.Bridge.PairRoute.CmpF.atom ×2, Cleap.Bridge.PairComplete.Cmp.var ×1
Cleap.Bridge.G3Query.rel.cmpF: derived from Cleap.Bridge.G3Query.rel.cmpAt by the `let` rule (cmpF_of_openN; each public value completed at its own root)
added: [Cleap.Bridge.G3Query.rel.cmpAt,
 Cleap.Bridge.G3Query.rel.cmpF,
 Cleap.Bridge.G3Query.rel.graphCovers,
 Cleap.Bridge.G3Query.rel.coversAt,
 Cleap.Bridge.G3Query.rel.coversAtRead]
-/
#guard_msgs in
#logic_graph_covers rel

/-- The selection is data (S1): positions as gaps, types, roots and source names. -/
example : rel.pubs = [⟨0, [0], "x"⟩, ⟨1, [2], "y"⟩] := rfl
example : rel.sel = [⟨0, .nat⟩, ⟨1, .nat⟩] := rfl

/-- **The user's soundness theorem for two inputs**, as generated: named binders, source order. -/
example : ∀ (x y : Nat) (σ : Valuation) (v : Val .nat),
    PVal.gval (σ (.prog [0])) = Val.ofNat x → PVal.gval (σ (.prog [2])) = Val.ofNat y →
    CandRep rel.ctx rel.L Cleap.Bridge.scalarView σ v →
    selGraph rel.sel rel.body (Val.ofNat x, Val.ofNat y, ()) v :=
  rel.soundAt

/-- **The user's coverage theorem for two inputs**, as generated: late representation at a
valuation of the domain whose two public roots are the numerals. -/
example : ∀ (x y : Nat) (v : Val .nat), selGraph rel.sel rel.body (Val.ofNat x, Val.ofNat y, ()) v →
    ∃ σ, Dom rel.ctx (ifaceN rel.pubs) σ ∧ σ (.prog [0]) = Cleap.Tests.AtomSurface.gn x ∧
      σ (.prog [2]) = Cleap.Tests.AtomSurface.gn y ∧
      LateRep rel.ctx Cleap.Bridge.defaultSchedule rel.L Cleap.Bridge.scalarView σ v :=
  rel.coversAt

/-- At `x = 0, y = 1` the output is `1`. -/
theorem t1_pos : selGraph rel.sel rel.body (Val.ofNat 0, Val.ofNat 1, ()) (Val.ofNat 1) :=
  ⟨Total.ofNat 1, Derives.let_ (u := Val.ofNat 1) Derives.free
    (.guard (.atom rfl rfl) (.guard (.atom rfl rfl) (Derives.var (Le.refl _))))⟩

/-- At `x = 1, y = 0` there is no output: `1 + 1 ≤ 0` fails. -/
theorem t1_neg (v : Val .nat) : ¬ selGraph rel.sel rel.body (Val.ofNat 1, Val.ofNat 0, ()) v := by
  rintro ⟨hv, hd⟩
  obtain ⟨w, -, hw⟩ := Cleap.Source.Derives.let_iff.mp hd
  rcases Cleap.Source.Derives.guard_iff.mp hw with h | ⟨ha, -⟩
  · exact hv.ne_bot h
  · rcases Cleap.Source.Derives.atom_iff.mp ha with h | ⟨-, s, hs, ht⟩
    · cases h
    · rw [show Cleap.Source.linVal _ _ = some 1 from rfl] at hs
      cases hs
      exact absurd ht (by decide)

/-- **T1.** The graph is not symmetric in its two inputs. -/
theorem t1_not_symmetric :
    ¬ ∀ x y v, selGraph rel.sel rel.body (x, y, ()) v ↔ selGraph rel.sel rel.body (y, x, ()) v :=
  fun h => t1_neg _ ((h _ _ _).mp t1_pos)

/-- **T1, read as a user would**: the inputs `0`, `1` and the output `1` are represented together,
late, at one valuation whose roots `[0]` and `[2]` are the numerals `0` and `1`. -/
theorem t1_covered : ∃ σ, Dom rel.ctx (ifaceN rel.pubs) σ ∧
    σ (.prog [0]) = Cleap.Tests.AtomSurface.gn 0 ∧ σ (.prog [2]) = Cleap.Tests.AtomSurface.gn 1 ∧
    LateRep rel.ctx Cleap.Bridge.defaultSchedule rel.L Cleap.Bridge.scalarView σ (Val.ofNat 1) :=
  rel.coversAt 0 1 _ t1_pos

/-- **T1, soundness**: wherever the roots decode to `1` and `0`, nothing is represented. -/
theorem t1_nothing (σ : Valuation) (v : Val .nat)
    (hx : PVal.gval (σ (.prog [0])) = Val.ofNat 1) (hy : PVal.gval (σ (.prog [2])) = Val.ofNat 0) :
    ¬ CandRep rel.ctx rel.L Cleap.Bridge.scalarView σ v :=
  fun hr => t1_neg v (rel.soundAt 1 0 σ v hx hy hr)

/-! ## S6: the private unknown elsewhere -/

/-- `rel` with the private unknown first. -/
@[logic] def relW : N := let w : N := free; let x : N := free; let y : N := free;
  atom!(x + 1 ≤ y) &> atom!(w = x + y) &> w

/-- `rel` with the private unknown last. -/
@[logic] def relL : N := let x : N := free; let y : N := free; let w : N := free;
  atom!(x + 1 ≤ y) &> atom!(w = x + y) &> w

/--
info: #logic_graph Cleap.Bridge.G3Query.relW: 2 public binder(s), in source order (the order of the public environment):
  x: leading unknown 1, root [1]
  y: leading unknown 2, root [2]
private leading unknowns: [w (0)]
names: read off the binders of `LogicSkel.Cleap.Bridge.G3Query.relW`, as the elaborator recorded them; positions and roots are checked by the kernel (`Cleap.Bridge.G3Query.relW.opened`, `Cleap.Bridge.G3Query.relW.pubsTyped`)
relW.graph_iff: at the input x, y, the number v is in the graph exactly when x + 1 ≤ y ∧ v = x + y (on numbers: the private unknown is the result, removed by the one-point rule)
added: [Cleap.Bridge.G3Query.relW.pubs,
 Cleap.Bridge.G3Query.relW.sel,
 Cleap.Bridge.G3Query.relW.body,
 Cleap.Bridge.G3Query.relW.opened,
 Cleap.Bridge.G3Query.relW.graph,
 Cleap.Bridge.G3Query.relW.pubsTyped,
 Cleap.Bridge.G3Query.relW.pubsNodup,
 Cleap.Bridge.G3Query.relW.graph_iff]
-/
#guard_msgs in
#logic_graph relW public x y

/--
info: #logic_graph Cleap.Bridge.G3Query.relL: 2 public binder(s), in source order (the order of the public environment):
  x: leading unknown 0, root [0]
  y: leading unknown 1, root [1]
private leading unknowns: [w (2)]
names: read off the binders of `LogicSkel.Cleap.Bridge.G3Query.relL`, as the elaborator recorded them; positions and roots are checked by the kernel (`Cleap.Bridge.G3Query.relL.opened`, `Cleap.Bridge.G3Query.relL.pubsTyped`)
relL.graph_iff: at the input x, y, the number v is in the graph exactly when x + 1 ≤ y ∧ v = x + y (on numbers: the private unknown is the result, removed by the one-point rule)
added: [Cleap.Bridge.G3Query.relL.pubs,
 Cleap.Bridge.G3Query.relL.sel,
 Cleap.Bridge.G3Query.relL.body,
 Cleap.Bridge.G3Query.relL.opened,
 Cleap.Bridge.G3Query.relL.graph,
 Cleap.Bridge.G3Query.relL.pubsTyped,
 Cleap.Bridge.G3Query.relL.pubsNodup,
 Cleap.Bridge.G3Query.relL.graph_iff]
-/
#guard_msgs in
#logic_graph relL public x y

/-- **S6.** Moving the private unknown changes the selection's gaps and the roots, not the open
term: the user's graph is the same, at the same named environment. -/
example : relW.body = rel.body := rfl
example : relL.body = rel.body := rfl
theorem s6_same_graph (x y : Val .nat) (v : Val .nat) :
    selGraph relW.sel relW.body (x, y, ()) v ↔ selGraph rel.sel rel.body (x, y, ()) v := Iff.rfl

/-! ## T2 (S1, S3): moving only the index, keeping the name, is refused -/

/-- The program of `rel`, with `w` and `y` public: the open term the mutant needs. -/
@[logic] def relWY : N := let x : N := free; let w : N := free; let y : N := free;
  atom!(x + 1 ≤ y) &> atom!(w = x + y) &> w

/--
info: #logic_graph Cleap.Bridge.G3Query.relWY: 2 public binder(s), in source order (the order of the public environment):
  w: leading unknown 1, root [1]
  y: leading unknown 2, root [2]
private leading unknowns: [x (0)]
names: read off the binders of `LogicSkel.Cleap.Bridge.G3Query.relWY`, as the elaborator recorded them; positions and roots are checked by the kernel (`Cleap.Bridge.G3Query.relWY.opened`, `Cleap.Bridge.G3Query.relWY.pubsTyped`)
relWY.graph_iff: at the input w, y, the result v is in the graph exactly when y ≤ w ∧ w - y + 1 ≤ y ∧ v = Val.ofNat w (the private unknown is fixed by a guard, solved as x + y = w, and substituted; the premise y ≤ w says that the substituted term is a number)
added: [Cleap.Bridge.G3Query.relWY.pubs,
 Cleap.Bridge.G3Query.relWY.sel,
 Cleap.Bridge.G3Query.relWY.body,
 Cleap.Bridge.G3Query.relWY.opened,
 Cleap.Bridge.G3Query.relWY.graph,
 Cleap.Bridge.G3Query.relWY.pubsTyped,
 Cleap.Bridge.G3Query.relWY.pubsNodup,
 Cleap.Bridge.G3Query.relWY.graph_iff]
-/
#guard_msgs in
#logic_graph relWY public w y

/-- **T2, in the kernel.** The selection is the proposition's index: the open term of `x, y`
does not open the source at the moved selection (`w, y`). -/
theorem t2_kernel : ¬ OpenAt relWY.sel (source% rel) rel.body := fun h => by
  have := relWY.opened.unique h
  cases this

/-- The program of `rel` once more, for the mutant. -/
@[logic] def relM : N := let x : N := free; let w : N := free; let y : N := free;
  atom!(x + 1 ≤ y) &> atom!(w = x + y) &> w

/-! The mutant's declarations, written by hand: `relWY`'s selection with only the name changed back
to `x`. Every proof is the kernel's; only the name disagrees with the skeleton. -/

def relM.pubs : Cleap.Bridge.Graph.NumSel := [⟨1, [1], "x"⟩, ⟨0, [2], "y"⟩]
def relM.sel : Cleap.Bridge.Graph.Sel := Cleap.Bridge.Graph.NumSel.sel relM.pubs
noncomputable def relM.body : Cleap.Source.Tm [.nat, .nat] .nat := relWY.body
theorem relM.opened : OpenAt relM.sel (source% relM) relM.body := relWY.opened
noncomputable def relM.graph : KicsLean.Graph.Query (Val .nat) := Cleap.Bridge.Graph.queryN relM.pubs relM.body
theorem relM.pubsTyped : ∀ p ∈ Cleap.Bridge.Graph.NumSel.roots relM.pubs,
    relM.ctx p = some (KicsLean.Site.data KicsLean.TypeCode.nat) := by decide
theorem relM.pubsNodup : (Cleap.Bridge.Graph.NumSel.roots relM.pubs).Nodup := by decide

/--
error: #logic_graph_sound: the selection `Cleap.Bridge.G3Query.relM.pubs` puts `x` at leading unknown 1, which the skeleton names `w` (`x` is leading unknown 0); the name and the position disagree
-/
#guard_msgs in
#logic_graph_sound relM

/--
error: #logic_graph_covers: the selection `Cleap.Bridge.G3Query.relM.pubs` puts `x` at leading unknown 1, which the skeleton names `w` (`x` is leading unknown 0); the name and the position disagree
-/
#guard_msgs in
#logic_graph_covers relM

/-! ## T3 (S2): an opening proved through a helper theorem -/

/-- The program of `rel` once more. -/
@[logic] def relH : N := let x : N := free; let w : N := free; let y : N := free;
  atom!(x + 1 ≤ y) &> atom!(w = x + y) &> w

/-- A helper theorem: the opening of `relH`'s source at `x, y`. Its proof term is a constant (another
query's opening), not the constructor spine the generator would write. -/
theorem relH_opening : OpenAt rel.sel (source% relH) rel.body := rel.opened

def relH.pubs : Cleap.Bridge.Graph.NumSel := [⟨0, [0], "x"⟩, ⟨1, [2], "y"⟩]
def relH.sel : Cleap.Bridge.Graph.Sel := Cleap.Bridge.Graph.NumSel.sel relH.pubs
noncomputable def relH.body : Cleap.Source.Tm [.nat, .nat] .nat := rel.body
theorem relH.opened : OpenAt relH.sel (source% relH) relH.body := relH_opening
noncomputable def relH.graph : KicsLean.Graph.Query (Val .nat) := Cleap.Bridge.Graph.queryN relH.pubs relH.body
theorem relH.pubsTyped : ∀ p ∈ Cleap.Bridge.Graph.NumSel.roots relH.pubs,
    relH.ctx p = some (KicsLean.Site.data KicsLean.TypeCode.nat) := by decide
theorem relH.pubsNodup : (Cleap.Bridge.Graph.NumSel.roots relH.pubs).Nodup := by decide

/--
info: #logic_graph_sound Cleap.Bridge.G3Query.relH: public roots [[0], [2]]
Cleap.Bridge.G3Query.relH.sndAt: 12 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×1, Cleap.Bridge.PairSound.Snd.free ×1, Cleap.Bridge.PairSound.Snd.atom ×2, Cleap.Bridge.PairSound.OpsRel.cons ×5, Cleap.Bridge.PairSound.OpsRel.nil ×2, Cleap.Bridge.PairSound.Snd.var ×1
Cleap.Bridge.G3Query.relH.snd: derived from Cleap.Bridge.G3Query.relH.sndAt by the `let` rule (snd_of_openN)
added: [Cleap.Bridge.G3Query.relH.sndAt,
 Cleap.Bridge.G3Query.relH.graphSound,
 Cleap.Bridge.G3Query.relH.soundAt,
 Cleap.Bridge.G3Query.relH.snd]
-/
#guard_msgs in
#logic_graph_sound relH

/--
info: #logic_graph_covers Cleap.Bridge.G3Query.relH at Cleap.Bridge.defaultSchedule: public roots [[0], [2]]
route: resource growth and the solver's progress along a leaf
Cleap.Bridge.G3Query.relH.cmpAt: 8 rule applications: Cleap.Bridge.PairGenRules.CmpF.letC ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×2, Cleap.Bridge.PairComplete.Cmp.free ×1, Cleap.Bridge.PairComplete.Supp.hole ×1, Cleap.Bridge.PairRoute.CmpF.atom ×2, Cleap.Bridge.PairComplete.Cmp.var ×1
Cleap.Bridge.G3Query.relH.cmpF: derived from Cleap.Bridge.G3Query.relH.cmpAt by the `let` rule (cmpF_of_openN; each public value completed at its own root)
added: [Cleap.Bridge.G3Query.relH.cmpAt,
 Cleap.Bridge.G3Query.relH.cmpF,
 Cleap.Bridge.G3Query.relH.graphCovers,
 Cleap.Bridge.G3Query.relH.coversAt]
-/
#guard_msgs in
#logic_graph_covers relH

/-- **T3.** Accepted, at the same selection: the user's theorems have `rel`'s statements. -/
example : relH.sel = rel.sel := rfl
example : ∀ (x y : Nat) (v : Val .nat), selGraph relH.sel relH.body (Val.ofNat x, Val.ofNat y, ()) v →
    ∃ σ, Dom relH.ctx (ifaceN relH.pubs) σ ∧ σ (.prog [0]) = Cleap.Tests.AtomSurface.gn x ∧
      σ (.prog [2]) = Cleap.Tests.AtomSurface.gn y ∧
      LateRep relH.ctx Cleap.Bridge.defaultSchedule relH.L Cleap.Bridge.scalarView σ v :=
  relH.coversAt

/-! ## T4 (S7): the two public binders swapped in source order -/

/-- `y` is the successor or more of `x`; the output is `y`. -/
@[logic] def rel2 : N := let x : N := free; let y : N := free; atom!(x + 1 ≤ y) &> y

/-- The same program with the binders of `x` and `y` written the other way round. -/
@[logic] def rel2Sw : N := let y : N := free; let x : N := free; atom!(x + 1 ≤ y) &> y

/--
info: #logic_graph Cleap.Bridge.G3Query.rel2: 2 public binder(s), in source order (the order of the public environment):
  x: leading unknown 0, root [0]
  y: leading unknown 1, root [1]
private leading unknowns: []
names: read off the binders of `LogicSkel.Cleap.Bridge.G3Query.rel2`, as the elaborator recorded them; positions and roots are checked by the kernel (`Cleap.Bridge.G3Query.rel2.opened`, `Cleap.Bridge.G3Query.rel2.pubsTyped`)
rel2.graph_iff: at the input x, y, the result v is in the graph exactly when x + 1 ≤ y ∧ v = Val.ofNat y
added: [Cleap.Bridge.G3Query.rel2.pubs,
 Cleap.Bridge.G3Query.rel2.sel,
 Cleap.Bridge.G3Query.rel2.body,
 Cleap.Bridge.G3Query.rel2.opened,
 Cleap.Bridge.G3Query.rel2.graph,
 Cleap.Bridge.G3Query.rel2.pubsTyped,
 Cleap.Bridge.G3Query.rel2.pubsNodup,
 Cleap.Bridge.G3Query.rel2.graph_iff]
-/
#guard_msgs in
#logic_graph rel2 public x y

/--
info: #logic_graph Cleap.Bridge.G3Query.rel2Sw: 2 public binder(s), in source order (the order of the public environment):
  y: leading unknown 0, root [0]
  x: leading unknown 1, root [1]
private leading unknowns: []
names: read off the binders of `LogicSkel.Cleap.Bridge.G3Query.rel2Sw`, as the elaborator recorded them; positions and roots are checked by the kernel (`Cleap.Bridge.G3Query.rel2Sw.opened`, `Cleap.Bridge.G3Query.rel2Sw.pubsTyped`)
rel2Sw.graph_iff: at the input y, x, the result v is in the graph exactly when x + 1 ≤ y ∧ v = Val.ofNat y
added: [Cleap.Bridge.G3Query.rel2Sw.pubs,
 Cleap.Bridge.G3Query.rel2Sw.sel,
 Cleap.Bridge.G3Query.rel2Sw.body,
 Cleap.Bridge.G3Query.rel2Sw.opened,
 Cleap.Bridge.G3Query.rel2Sw.graph,
 Cleap.Bridge.G3Query.rel2Sw.pubsTyped,
 Cleap.Bridge.G3Query.rel2Sw.pubsNodup,
 Cleap.Bridge.G3Query.rel2Sw.graph_iff]
-/
#guard_msgs in
#logic_graph rel2Sw public x y

/-- The swapped source is the original with its first two unknowns exchanged. -/
example : source% rel2 = .let_ .free (.let_ .free rel2.body) := rfl
example : source% rel2Sw =
    .let_ .free (.let_ .free (rel2.body.rename Cleap.Bridge.Graph.swapRen)) := rfl

/-- **T4, the permutation (S7).** The swapped query's environment is `(y, x)`, in its source
order; its graph there is the original's at `(x, y)`. Proved from `Fixed.exch_iff`, not by
evaluating either graph. -/
theorem t4_perm (x y v : Val .nat) :
    selGraph rel2Sw.sel rel2Sw.body (y, x, ()) v ↔ selGraph rel2.sel rel2.body (x, y, ()) v := by
  rw [Cleap.Bridge.Graph.selGraph_iff_fixed rel2Sw.opened,
    Cleap.Bridge.Graph.selGraph_iff_fixed rel2.opened]
  exact and_congr_right fun _ =>
    Fixed.exch_iff [⟨0, .nat⟩, ⟨0, .nat⟩] (x, y, ()) .nil rel2.body v

theorem t4_pos : selGraph rel2.sel rel2.body (Val.ofNat 0, Val.ofNat 1, ()) (Val.ofNat 1) :=
  ⟨Total.ofNat 1, .guard (.atom rfl rfl) (Derives.var (Le.refl _))⟩

theorem t4_swapped_empty (v : Val .nat) :
    ¬ selGraph rel2Sw.sel rel2Sw.body (Val.ofNat 0, Val.ofNat 1, ()) v := by
  rintro ⟨hv, hd⟩
  rcases Cleap.Source.Derives.guard_iff.mp hd with h | ⟨ha, -⟩
  · exact hv.ne_bot h
  · rcases Cleap.Source.Derives.atom_iff.mp ha with h | ⟨-, s, hs, ht⟩
    · cases h
    · rw [show Cleap.Source.linVal _ _ = some 1 from rfl] at hs
      cases hs
      exact absurd ht (by decide)

/-- **T4, the graphs differ at `(0, 1)`**: read with the same coordinates, the two queries disagree,
so the permutation is needed (never a silent swap). -/
theorem t4_differ :
    ¬ ∀ v, selGraph rel2Sw.sel rel2Sw.body (Val.ofNat 0, Val.ofNat 1, ()) v ↔
      selGraph rel2.sel rel2.body (Val.ofNat 0, Val.ofNat 1, ()) v :=
  fun h => t4_swapped_empty _ ((h _).mpr t4_pos)

/-! ## T5 (A4, A5): an unread input, and coverage with no solver premise -/

set_option linter.unusedVariables false in
/-- Reads `y` only. -/
@[logic] def const2 : N := let x : N := free; let y : N := free; N.succ y

/--
info: #logic_graph Cleap.Bridge.G3Query.const2: 2 public binder(s), in source order (the order of the public environment):
  x: leading unknown 0, root [0] (not read by the program: an unconstrained input; root from allocation)
  y: leading unknown 1, root [1]
private leading unknowns: []
names: read off the binders of `LogicSkel.Cleap.Bridge.G3Query.const2`, as the elaborator recorded them; positions and roots are checked by the kernel (`Cleap.Bridge.G3Query.const2.opened`, `Cleap.Bridge.G3Query.const2.pubsTyped`)
const2.graph_iff: at the input x, y, the result v is in the graph exactly when v = Val.ofNat (y + 1)
added: [Cleap.Bridge.G3Query.const2.pubs,
 Cleap.Bridge.G3Query.const2.sel,
 Cleap.Bridge.G3Query.const2.body,
 Cleap.Bridge.G3Query.const2.opened,
 Cleap.Bridge.G3Query.const2.graph,
 Cleap.Bridge.G3Query.const2.pubsTyped,
 Cleap.Bridge.G3Query.const2.pubsNodup,
 Cleap.Bridge.G3Query.const2.graph_iff]
-/
#guard_msgs in
#logic_graph const2 public x y

/--
info: #logic_graph_sound Cleap.Bridge.G3Query.const2: public roots [[0], [1]]
Cleap.Bridge.G3Query.const2.sndAt: 2 rule applications: Cleap.Bridge.PairSound.Snd.succ ×1, Cleap.Bridge.PairSound.Snd.var ×1
Cleap.Bridge.G3Query.const2.snd: derived from Cleap.Bridge.G3Query.const2.sndAt by the `let` rule (snd_of_openN)
added: [Cleap.Bridge.G3Query.const2.sndAt,
 Cleap.Bridge.G3Query.const2.graphSound,
 Cleap.Bridge.G3Query.const2.soundAt,
 Cleap.Bridge.G3Query.const2.snd,
 Cleap.Bridge.G3Query.const2.soundAtRead]
-/
#guard_msgs in
#logic_graph_sound const2

/--
info: #logic_graph_covers Cleap.Bridge.G3Query.const2 at Cleap.Bridge.G2Query.noLeafSched: public roots [[0], [1]]
route: resource growth alone; no solver premise, by Cleap.Bridge.G3Query.const2.noAtom (added: the program posts no atom at any fuel)
Cleap.Bridge.G3Query.const2.cmpAt: 3 rule applications: Cleap.Bridge.PairRecGen.CmpF.succ ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×1, Cleap.Bridge.PairComplete.Cmp.var ×1
Cleap.Bridge.G3Query.const2.cmpF: derived from Cleap.Bridge.G3Query.const2.cmpAt by the `let` rule (cmpF_of_openN; each public value completed at its own root)
added: [Cleap.Bridge.G3Query.const2.noAtom,
 Cleap.Bridge.G3Query.const2.cmpAt,
 Cleap.Bridge.G3Query.const2.cmpF,
 Cleap.Bridge.G3Query.const2.graphCovers_at.Cleap.Bridge.G2Query.noLeafSched,
 Cleap.Bridge.G3Query.const2.coversAt_at.Cleap.Bridge.G2Query.noLeafSched,
 Cleap.Bridge.G3Query.const2.coversAtRead_at.Cleap.Bridge.G2Query.noLeafSched]
-/
#guard_msgs in
#logic_graph_covers const2 at Cleap.Bridge.G2Query.noLeafSched

/-- **A4.** The unread input's root is its allocation `[0]`; the graph does not depend on it. -/
example : const2.pubs = [⟨0, [0], "x"⟩, ⟨0, [1], "y"⟩] := rfl
theorem t5_indep (x x' y v : Val .nat) :
    selGraph const2.sel const2.body (x, y, ()) v ↔ selGraph const2.sel const2.body (x', y, ()) v :=
  and_congr_right fun _ => by
    show Derives (.cons y (.cons x .nil)) (.succ (.var .here)) v ↔
      Derives (.cons y (.cons x' .nil)) (.succ (.var .here)) v
    simp only [Cleap.Source.Derives.succ_iff, Cleap.Source.Derives.var_iff]
    rfl

/-- **A5.** Coverage at a schedule whose solver has no registered progress along a leaf: no solver
premise, by the generated `const2.noAtom`. -/
example : ∀ (x y : Nat) (v : Val .nat),
    selGraph const2.sel const2.body (Val.ofNat x, Val.ofNat y, ()) v →
    ∃ σ, Dom const2.ctx (ifaceN const2.pubs) σ ∧ σ (.prog [0]) = Cleap.Tests.AtomSurface.gn x ∧
      σ (.prog [1]) = Cleap.Tests.AtomSurface.gn y ∧
      LateRep const2.ctx Cleap.Bridge.G2Query.noLeafSched const2.L Cleap.Bridge.scalarView σ v :=
  const2.coversAt_at.Cleap.Bridge.G2Query.noLeafSched

-- **T5, the negative control.** `rel` posts atoms: at that schedule its coverage is refused, so
-- the solver premise stays where the discovery theorem needs it.
/--
error: #logic_graph_covers: the schedule `Cleap.Bridge.G2Query.noLeafSched` has no registered progress of its solver along a leaf (`@[logic_schedule_fact]`), and the program is not proved free of atoms: the reader classifies the program as joint (`Cleap.Bridge.G3Query.rel.L` may post an atom). Coverage is refused; the graph and its soundness do not need it
-/
#guard_msgs in
#logic_graph_covers rel at Cleap.Bridge.G2Query.noLeafSched

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.G3Query.rel.coversAt' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms rel.coversAt

/--
info: 'Cleap.Bridge.G3Query.rel.soundAt' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms rel.soundAt

/--
info: 'Cleap.Bridge.G3Query.t4_perm' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms t4_perm

/--
info: 'Cleap.Bridge.G3Query.t1_neg' does not depend on any axioms
-/
#guard_msgs in
#print axioms t1_neg

/--
info: 'Cleap.Bridge.G3Query.const2.coversAt_at.Cleap.Bridge.G2Query.noLeafSched' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms const2.coversAt_at.Cleap.Bridge.G2Query.noLeafSched

end Cleap.Bridge.G3Query
