import KicsLean.NegProjection
theorem CleapLibraryModule.KicsLean.Graph.runtime : True := trivial

/-!
# KicsLean.Graph: the public graph of a query (step G1)

doc/TASK-G1.md (G1.1, G1.2, G1.5; X1–X9, Y2–Y4); doc/DESIGN.md D43, D36; doc/NEGATION.md.

Every correctness statement before this step is about a closed query: a set of results. Negation,
and a capsule that hides some inputs, need more: which result goes with which public input. This
module states that relation abstractly. It says nothing about how a graph is read from a source
term or how a search represents a value: both are parameters. `Cleap/Bridge/Graph.lean` reads the
graph from the source (X9) and proves the two statements of X3 for the search (Y1).

* **G1.1, the statement.** A query with public inputs (`Query`, X1): its polarity, its interface
  (NEG2's `Interface`, a list of public roots with their whole subtrees) and its graph `graph ρ v`,
  with the observed value `v` an explicit index (X2), never folded into the valuation. The graph
  reads only the interface (`Query.invariant`, Y3): two valuations that differ only in private
  roots and choice identifiers have the same graph (X4).
* **The two statements of X3**, relative to what a search counts as representing a value at a
  valuation (`Rep`): soundness (`GraphSound`), every represented value at a valuation agreeing with
  `ρ` is in the graph at `ρ`; coverage (`GraphCovers`), every value in the graph at a public `ρ` is
  represented at some valuation agreeing with `ρ`. Two statements, each with its own `Rep`.
* **G1.2, closed from graph (X5, Y2).** The closed relation hides the public assignment
  (`closed`). Graph soundness gives closed soundness, graph coverage gives closed coverage. Not the
  converse: two graphs with one closed relation (`closed_not_determines`, the hidden bit; the
  search-level mutant is G1.4 in `Cleap/Bridge/G1Mutant.lean`).
* **Merging (X6).** `ClosedUnderGlue X A`: the premise a merge inside a domain `A` needs. The
  admissible valuations of a typing context have it (`closedUnderGlue_admissible`, NEG2's
  `glue_admissible`); a domain that relates two roots need not (T3, `Cleap/Bridge/G1Scratch.lean`).
  No lemma merges inside an arbitrary domain.
* **G1.5, the negation interface (X7–X9, Y4).** Results of a request indexed by the same data:
  the query's polarity and interface, and the observed value. A result is a full answer or a
  one with an explicit gap (`Gap`, X8); only full answers enter NEG2's answer relation, so
  unresolved, cut and incomplete results are never negative evidence (`rel_false_of_noNeg`). Each
  result carries its own stage (X7): no statement compares two stages. Soundness is stated against
  the graph, which is defined independently of the answers (X9, `graphEvidence`, `project_graph`);
  coverage is the positive half against the graph (`PosCovers`), never `project_covers_self`.
-/

namespace KicsLean

namespace Graph

open NegProjection Interface

/-! ## G1.1: a query with public inputs (X1, X2, X4; Y3) -/

/-- **A query with public inputs** (X1, X2). Polarity and the public inputs belong to the query,
not to an answer (X1). The graph relates a public assignment `ρ` to an observed value `v`; the
observation is an explicit index (X2). It reads only the interface (Y3), so private roots and
choice identifiers never appear in it (X4). -/
structure Query (γ : Type) where
  /-- The polarity of the request: `true` for the positive request (X1). -/
  sign : Bool
  /-- The public inputs: a list of roots, each with its whole subtree (X1, NEG2's `Interface`). -/
  iface : Interface
  /-- The graph: `graph ρ v` when `v` is an observed value of the query at the public
  assignment `ρ` (X2). -/
  graph : Valuation → γ → Prop
  /-- **Y3 (X4).** The graph reads only the interface. -/
  invariant : ∀ v, iface.Invariant (graph · v)

variable {γ : Type}

/-- **Y3 (X4)**, as an equivalence: valuations that agree on the interface (they may differ in
every private root and every choice identifier) have the same graph. -/
theorem Query.graph_agree (q : Query γ) {ρ ρ' : Valuation} (h : q.iface.Agree ρ ρ') (v : γ) :
    q.graph ρ v ↔ q.graph ρ' v :=
  (q.invariant v).iff h

/-! ## X3: the two statements, relative to a representation -/

/-- **Soundness at a fixed public assignment** (X3, first statement). `Rep σ v`: the search
represents `v` at the valuation `σ` (a candidate whose branch holds at `σ`, with an instance that
`σ` reads as `v`). Every value represented at a valuation agreeing with `ρ` on the interface is in
the graph at `ρ`. -/
def GraphSound (q : Query γ) (Rep : Valuation → γ → Prop) : Prop :=
  ∀ ρ σ v, q.iface.Agree ρ σ → Rep σ v → q.graph ρ v

/-- **Coverage at a fixed public assignment** (X3, second statement). For every public assignment
`ρ` of the domain `A` (it extends to a valuation of `A`) and every value in the graph at `ρ`, a
valuation of the domain that agrees with `ρ` on the interface represents it. -/
def GraphCovers (A : Valuation → Prop) (q : Query γ) (Rep : Valuation → γ → Prop) : Prop :=
  ∀ ρ, Public A q.iface ρ → ∀ v, q.graph ρ v → ∃ σ, A σ ∧ q.iface.Agree ρ σ ∧ Rep σ v

/-- Soundness can be checked at `σ` itself: by invariance, the graph at `σ` moves to every `ρ`
that agrees with it. -/
theorem graphSound_of_self {q : Query γ} {Rep : Valuation → γ → Prop}
    (h : ∀ σ v, Rep σ v → q.graph σ v) : GraphSound q Rep :=
  fun _ σ v hag hr => (q.graph_agree hag v).mpr (h σ v hr)

/-- Soundness is antitone in what is represented. -/
theorem GraphSound.mono {q : Query γ} {Rep Rep' : Valuation → γ → Prop}
    (h : ∀ σ v, Rep' σ v → Rep σ v) (hs : GraphSound q Rep) : GraphSound q Rep' :=
  fun ρ σ v hag hr => hs ρ σ v hag (h σ v hr)

/-- Coverage is monotone in what is represented. -/
theorem GraphCovers.mono {A : Valuation → Prop} {q : Query γ} {Rep Rep' : Valuation → γ → Prop}
    (h : ∀ σ v, Rep σ v → Rep' σ v) (hc : GraphCovers A q Rep) : GraphCovers A q Rep' :=
  fun ρ hρ v hv => let ⟨σ, hA, hag, hr⟩ := hc ρ hρ v hv; ⟨σ, hA, hag, h σ v hr⟩

/-! ## G1.2: the closed statement derived from the graph (X5, Y2) -/

/-- **The closed relation** (X5): the graph with the public assignment hidden, over the domain `A`.
-/
def closed (A : Valuation → Prop) (q : Query γ) (v : γ) : Prop :=
  ∃ ρ, A ρ ∧ q.graph ρ v

/-- **Y2, soundness.** Graph soundness gives closed soundness: a value represented at a valuation
of the domain is in the closed relation (take `ρ := σ`). -/
theorem GraphSound.closed {A : Valuation → Prop} {q : Query γ} {Rep : Valuation → γ → Prop}
    (hs : GraphSound q Rep) {σ : Valuation} {v : γ} (hA : A σ) (hr : Rep σ v) : closed A q v :=
  ⟨σ, hA, hs σ σ v (Agree.refl _ σ) hr⟩

/-- **Y2, coverage.** Graph coverage gives closed coverage: every value of the closed relation is
represented at some valuation. The public assignment, which the closed form hides, is forgotten. -/
theorem GraphCovers.closed {A : Valuation → Prop} {q : Query γ} {Rep : Valuation → γ → Prop}
    (hc : GraphCovers A q Rep) {v : γ} (hv : closed A q v) : ∃ σ, A σ ∧ Rep σ v :=
  let ⟨ρ, hA, hg⟩ := hv
  let ⟨σ, hA', _, hr⟩ := hc ρ (public_of_mem q.iface hA) v hg
  ⟨σ, hA', hr⟩

/-- **X5, not the converse.** Two queries over one Boolean public root, reading it as a bit `b`:
the graph of the first is `v = b`, of the second `v = !b`. Their closed relations agree, their
graphs don't. No closed statement can tell a query from its mutant (G1.4). -/
def bitQuery (X : Interface) (bit : Valuation → Bool) (hbit : ∀ σ τ, X.Agree σ τ → bit σ = bit τ)
    (flip : Bool) : Query Bool where
  sign := true
  iface := X
  graph ρ v := v = (if flip then !bit ρ else bit ρ)
  invariant _ σ τ hag h := by rw [h, hbit σ τ hag]

/-- **X5, the hidden bit** (`closed_same` and `graph_differs` of the brief, at the level of
queries). Given a domain in which the public bit takes both values, the query that returns it and
its complement have the same closed relation and different graphs. -/
theorem closed_not_determines {A : Valuation → Prop} {X : Interface} {bit : Valuation → Bool}
    {hbit : ∀ σ τ, X.Agree σ τ → bit σ = bit τ} (h0 : ∃ ρ, A ρ ∧ bit ρ = false)
    (h1 : ∃ ρ, A ρ ∧ bit ρ = true) :
    (∀ v, closed A (bitQuery X bit hbit false) v ↔ closed A (bitQuery X bit hbit true) v) ∧
      ¬ ∀ ρ v, ((bitQuery X bit hbit false).graph ρ v ↔ (bitQuery X bit hbit true).graph ρ v) := by
  obtain ⟨ρ₀, hA₀, hb₀⟩ := h0
  obtain ⟨ρ₁, hA₁, hb₁⟩ := h1
  refine ⟨fun v => ?_, fun h => ?_⟩
  · simp only [closed, bitQuery, Bool.false_eq_true, ite_false, ite_true]
    constructor
    · rintro ⟨ρ, hA, rfl⟩
      cases hb : bit ρ
      · exact ⟨ρ₁, hA₁, by rw [hb₁]; rfl⟩
      · exact ⟨ρ₀, hA₀, by rw [hb₀]; rfl⟩
    · rintro ⟨ρ, hA, rfl⟩
      cases hb : bit ρ
      · exact ⟨ρ₁, hA₁, by rw [hb₁]; rfl⟩
      · exact ⟨ρ₀, hA₀, by rw [hb₀]; rfl⟩
  · have := (h ρ₀ false).mp (by simp [bitQuery, hb₀])
    simp [bitQuery, hb₀] at this

/-! ## X6: merging inside a domain -/

/-- **The premise of a merge** (X6): the domain `A` is closed under gluing on the interface `X`. -/
def ClosedUnderGlue (X : Interface) (A : Valuation → Prop) : Prop :=
  ∀ σ τ, A σ → A τ → A (X.glue σ τ)

/-- **The merge lemma** (X6): its premise is the closure proof; there is no merge lemma for an
arbitrary domain. -/
theorem glue_mem {X : Interface} {A : Valuation → Prop} (h : ClosedUnderGlue X A) {σ τ : Valuation}
    (hσ : A σ) (hτ : A τ) : A (X.glue σ τ) :=
  h σ τ hσ hτ

/-- The admissible valuations of a typing context are closed under gluing (NEG2's
`glue_admissible`): a typing context constrains each root alone. -/
theorem closedUnderGlue_admissible (X : Interface) (Γ : TypingCtx) :
    ClosedUnderGlue X (Admissible Γ) :=
  fun _ _ hσ hτ => X.glue_admissible hσ hτ

/-- An intersection of domains closed under gluing is closed under gluing. -/
theorem ClosedUnderGlue.inter {X : Interface} {A B : Valuation → Prop} (hA : ClosedUnderGlue X A)
    (hB : ClosedUnderGlue X B) : ClosedUnderGlue X (fun σ => A σ ∧ B σ) :=
  fun σ τ h₁ h₂ => ⟨hA σ τ h₁.1 h₂.1, hB σ τ h₁.2 h₂.2⟩

/-! ## G1.5: the negation interface, indexed by the same data (X7–X9, Y4) -/

/-- **Why a result is gapped** (X8). None of them is negative evidence. -/
inductive Gap where
  /-- A store model that did not lift to a witness, or a candidate whose label is unresolved
  (D36). -/
  | unresolved
  /-- The run was cut by fuel or by a resource bound before the result was decided. -/
  | cut
  /-- Elimination of a private variable is incomplete: the public residual is sound for the
  instances it names and promises nothing for the rest (NEG2, P4 of the review). -/
  | incomplete
  deriving DecidableEq, Repr

/-- **A result of a request of `q`** (G1.5), indexed by the same data as the graph: the observed
value `value` (X2), the stage it came from (X7), what one joint model must satisfy (`sat`, D41),
and either nothing missing (`gap = none`, a full answer of the query's polarity) or an explicit gap
(X8). A result has no sign of its own: its sign is the query's (X1). -/
structure Result (γ : Type) where
  /-- The observed value. -/
  value : γ
  /-- The stage of the run that produced it (X7). No statement here compares two stages. -/
  stage : Nat
  /-- Joint satisfaction at one valuation: bindings, aliases, choices, log, residual condition
  and result observation together (D41). -/
  sat : Valuation → Prop
  /-- `none` for a full answer; `some g` for a gapped result with gap `g` (X8). -/
  gap : Option Gap

/-- The full answers at the observed value `v` among the results of a request of polarity `s`:
NEG2's answers, signed by the query (X1). A gapped result is none of them (X8). -/
def answersAt (s : Bool) (rs : Result γ → Prop) (v : γ) (a : NegProjection.Answer) : Prop :=
  ∃ r, rs r ∧ r.gap = Option.none ∧ r.value = v ∧ a = ⟨s, r.sat⟩

/-- **X8.** Results of a positive request give no negative answer, whatever their gaps: the
negative relation is empty at every public valuation. A cut or unresolved run of a positive
request is never negative evidence. -/
theorem rel_false_of_noNeg {A : Valuation → Prop} {X : Interface} (rs : Result γ → Prop) (v : γ)
    (ρ : Valuation) : ¬ Rel A X (answersAt true rs v) false ρ := by
  rintro ⟨a, ⟨r, _, _, _, rfl⟩, hs, _⟩
  cases hs

/-- **X8**, for a request of either polarity: a gapped result never enters the answer relation. A
set of results that are all gapped has empty relations of both signs. -/
theorem rel_of_gapped {A : Valuation → Prop} {X : Interface} {s : Bool} {rs : Result γ → Prop}
    (hp : ∀ r, rs r → r.gap ≠ Option.none) (v : γ) (t : Bool) (ρ : Valuation) :
    ¬ Rel A X (answersAt s rs v) t ρ := by
  rintro ⟨a, ⟨r, hr, hg, _, rfl⟩, _, _⟩
  exact hp r hr hg

/-- **Y4, the specification.** The evidence at the public domain whose positive part is the graph
at the observed value `v`, and whose negative part is its refutation: stated from the graph alone,
independently of any answer (X9). -/
def graphEvidence (A : Valuation → Prop) (q : Query γ) (v : γ) : EvidenceOn (Public A q.iface) where
  pos ρ := q.graph ρ v
  neg ρ := ¬ q.graph ρ v
  disj _ _ hn hp := hn hp

/-- The specification is sound against the graph, at every public valuation. -/
theorem graphEvidence_sound (A : Valuation → Prop) (q : Query γ) (v : γ) :
    (graphEvidence A q v).Sound (q.graph · v) :=
  fun _ _ => ⟨id, id⟩

/-- **Y4, soundness of the answers** (X9). The full answers of a request of `q` at `v` are sound
against the graph at `v`: an answer of the query's polarity establishes its sign of the graph at
every valuation of the domain that satisfies it. Stated against the graph, which the answers do not
define. -/
def ResultsSound (A : Valuation → Prop) (q : Query γ) (rs : Result γ → Prop) : Prop :=
  ∀ v, AnswersSound A (answersAt q.sign rs v) (q.graph · v)

/-- `ResultsSound` from a check per result: each full result's model satisfies its sign of the
graph at its own value. -/
theorem ResultsSound.of_each {A : Valuation → Prop} {q : Query γ} {rs : Result γ → Prop}
    (h : ∀ r, rs r → r.gap = Option.none → ∀ σ, A σ → r.sat σ → Signed q.sign (q.graph σ r.value)) :
    ResultsSound A q rs := by
  rintro v a ⟨r, hr, hg, rfl, rfl⟩ σ hA hs
  exact h r hr hg σ hA hs

/-- **Y4, the projected evidence** (NEG2's `project`): the answer relations of a request, sound
against the graph, are evidence over the public valuations. -/
def projectGraph (A : Valuation → Prop) (q : Query γ) (rs : Result γ → Prop)
    (hs : ResultsSound A q rs) (v : γ) : EvidenceOn (Public A q.iface) :=
  project A q.iface (answersAt q.sign rs v) (q.graph · v) (q.invariant v) (hs v)

/-- **Y4**: the projected evidence is sound against the graph (NEG2's `project_sound`). -/
theorem projectGraph_sound {A : Valuation → Prop} {q : Query γ} {rs : Result γ → Prop}
    (hs : ResultsSound A q rs) (v : γ) : (projectGraph A q rs hs v).Sound (q.graph · v) :=
  project_sound (q.invariant v) (hs v)

/-- **Positive coverage against the graph** (Y4, X9): at every public valuation where the graph
holds at `v`, the positive relation of the results holds. The specification is the graph, not the
results' own relation (`project_covers_self` is not a coverage certificate). -/
def PosCovers (A : Valuation → Prop) (q : Query γ) (rs : Result γ → Prop) (v : γ) : Prop :=
  ∀ ρ, Public A q.iface ρ → (graphEvidence A q v).pos ρ → Rel A q.iface (answersAt q.sign rs v) true ρ

/-- Positive coverage, read through the projected evidence: its positive part holds wherever the
graph does. -/
theorem PosCovers.pos {A : Valuation → Prop} {q : Query γ} {rs : Result γ → Prop} {v : γ}
    (hs : ResultsSound A q rs) (h : PosCovers A q rs v) (ρ : Valuation)
    (hρ : Public A q.iface ρ) (hg : q.graph ρ v) : (projectGraph A q rs hs v).pos ρ :=
  h ρ hρ hg

/-! ## G2.5: a cut as an event of a round (A11; B4)

A cut is not a result: a budget can run out before any value exists, and a value made up to carry
`Gap.cut` would make the report depend on an arbitrary inhabitant of the result type. A round
reports its cuts beside its results, each with its cause and stage, and a branch location where
the search has one at hand. `Gap.cut` stays, for a value-bearing candidate cut later; nothing
here produces it. -/

/-- **Why a round was cut** (A11). -/
inductive CutCause where
  /-- The narrowing fuel ran out: the round met a `cut` node. -/
  | fuel
  /-- The node budget ran out with work left. -/
  | budget
  deriving DecidableEq, Repr

/-- **A cut** (A11): an event of a round, with its cause, the round's stage, and the decision path
of the branch where it happened, where the search reports one. -/
structure CutEvent where
  /-- Fuel or budget. -/
  cause : CutCause
  /-- The stage of the round (X7). -/
  stage : Nat
  /-- The branch, as a decision path, where one is at hand. -/
  loc : Option (List Nat)
  deriving DecidableEq, Repr

/-- **The report of one round** (A11): its results and, beside them, its cuts. -/
structure RoundReport (γ : Type) where
  /-- The results of the round. -/
  results : Result γ → Prop
  /-- The cuts of the round, as events. -/
  cuts : List CutEvent

/-- **B4, nothing negative from a positive round, cut or not**: whatever its cuts, the results of a
round of a positive request give no negative answer. -/
theorem RoundReport.noNeg {A : Valuation → Prop} {X : Interface} (rep : RoundReport γ) (v : γ)
    (ρ : Valuation) : ¬ Rel A X (answersAt true rep.results v) false ρ :=
  rel_false_of_noNeg rep.results v ρ

/-! ## Axioms (acceptance: at most `propext` and `Quot.sound`, no classical) -/

/-- info: 'KicsLean.Graph.graphSound_of_self' does not depend on any axioms -/
#guard_msgs in #print axioms graphSound_of_self
/-- info: 'KicsLean.Graph.GraphSound.closed' does not depend on any axioms -/
#guard_msgs in #print axioms GraphSound.closed
/-- info: 'KicsLean.Graph.GraphCovers.closed' does not depend on any axioms -/
#guard_msgs in #print axioms GraphCovers.closed
/-- info: 'KicsLean.Graph.closed_not_determines' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms closed_not_determines
/-- info: 'KicsLean.Graph.glue_mem' does not depend on any axioms -/
#guard_msgs in #print axioms glue_mem
/-- info: 'KicsLean.Graph.closedUnderGlue_admissible' does not depend on any axioms -/
#guard_msgs in #print axioms closedUnderGlue_admissible
/-- info: 'KicsLean.Graph.rel_false_of_noNeg' does not depend on any axioms -/
#guard_msgs in #print axioms rel_false_of_noNeg
/-- info: 'KicsLean.Graph.rel_of_gapped' does not depend on any axioms -/
#guard_msgs in #print axioms rel_of_gapped
/-- info: 'KicsLean.Graph.graphEvidence_sound' does not depend on any axioms -/
#guard_msgs in #print axioms graphEvidence_sound
/-- info: 'KicsLean.Graph.projectGraph_sound' does not depend on any axioms -/
#guard_msgs in #print axioms projectGraph_sound
/-- info: 'KicsLean.Graph.PosCovers.pos' does not depend on any axioms -/
#guard_msgs in #print axioms PosCovers.pos
/-- info: 'KicsLean.Graph.RoundReport.noNeg' does not depend on any axioms -/
#guard_msgs in #print axioms RoundReport.noNeg

end Graph

end KicsLean
