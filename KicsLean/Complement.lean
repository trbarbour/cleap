import KicsLean.Graph
theorem CleapLibraryModule.KicsLean.Complement.runtime : True := trivial

/-!
# KicsLean.Complement: what a complement is (step NEG3)

doc/TASK-NEG3.md (NEG3.1–NEG3.3, NEG3.6; D1–D10; E1, E5); doc/NEGATION.md (unit NEG3);
doc/REVIEW-S11-V12-G1-P12-E6.md (G1, item 4); doc/reports/REPORT-G1.md (F5); doc/DESIGN.md D43.

G1's negative evidence of a graph is its Lean refutation (`Graph.graphEvidence`), and G1's soundness
and coverage don't read the sign. That is right for a logically complete complement and wrong for an
open predicate, where a refutation may exist and no negative rule succeeds. This module fixes the
statement a negative request meets.

* **NEG3.1, observations (D1).** A specification carries an observation domain `obs`. Every claim of
  either sign quantifies over it, and every full result of a run carries a proof that its value is
  an observation (`Run.obs_full`): a negative search is never asked to produce, and never returns, a
  value outside it (for number results, an undefined value (⊥ inside)).
* **NEG3.2, one specification (D2, D5, D6).** `Spec` holds the domain, the public interface, the
  graph, the observations and the declared negative evidence `negEv` (E⁻), with E⁻ → ¬G on the
  observations as a field. A request is a sign; a run of a request is indexed by the specification
  (`Run S s`), so a run of `S` can't be checked against another graph (T6). The graph's own
  refutation is the instance of a specification whose rules are complete (`Spec.ofComplete`,
  `evidence_ofComplete`). "No result at ρ" is a different specification (`Spec.noResult`), stated and
  not built.
* **NEG3.3, three claims (D3, D4).** Negative soundness `NegSound` (R⁻ → E⁻, and so ¬G), negative
  coverage of the rules `NegCoversRules` (E⁻ → R⁻), refutation completeness `RefComplete`
  (¬G → E⁻). The literal dual of `PosCovers` (¬G → R⁻, `RefutesAll`) is a theorem from the second and
  the third (`refutesAll_of`, E1), never the definition of coverage.
* **D7, union.** A negatively sound run of a specification whose graph is a union of branches
  excludes every branch (`NegSound.excl_branch`).
* **D8, merging.** No definition here mentions `ClosedUnderGlue`; no proof here merges.
* **NEG3.6, a residual (D9, E5).** `Valid`: a full result's `sat` implies its sign of the graph on
  the observations. A `Display` shows valid full results as answers, gapped results as diagnostics,
  and marks the unexplored remainder with `Gap.incomplete`; neither of the last two enters an answer
  relation (`Display.rel_answers`), and a display gives no coverage claim (tests, T5).
* **D10, cuts.** Unresolved and cut are never negative evidence: a gapped result never enters an
  answer relation (`Graph.rel_of_gapped`), and a cut is G2's round event, not a result.
-/

namespace KicsLean

namespace Complement

open NegProjection Interface Graph

variable {γ : Type}

/-! ## NEG3.1 and NEG3.2: one specification (D1, D2) -/

/-- **One specification** (D2) with its **observation domain** (D1). Both requests are made from it;
neither can be given another graph. -/
structure Spec (γ : Type) where
  /-- The domain of valuations (for a query: the admissible, canonical ones). -/
  dom : Valuation → Prop
  /-- The public inputs (NEG2's `Interface`). -/
  iface : Interface
  /-- The graph `G`: `graph ρ v` when `v` is an observed value at the public assignment `ρ`. -/
  graph : Valuation → γ → Prop
  /-- The graph reads only the interface (G1's Y3). -/
  invariant : ∀ v, iface.Invariant (graph · v)
  /-- **D1.** The observation domain `O`: the values a request of either sign is about (for number
  results: the total values). -/
  obs : γ → Prop
  /-- **D2.** The declared negative evidence `E⁻`: what the negative rules establish. -/
  negEv : Valuation → γ → Prop
  /-- The negative evidence reads only the interface. -/
  negEv_invariant : ∀ v, iface.Invariant (negEv · v)
  /-- **D2.** The declared negative evidence refutes the graph on the observations. -/
  negEv_excl : ∀ ρ v, obs v → negEv ρ v → ¬ graph ρ v

namespace Spec

/-- The request of sign `s` as a G1 query: the specification's interface and graph, the given sign.
The two requests of one specification share the graph by construction. -/
def query (S : Spec γ) (s : Bool) : Query γ where
  sign := s
  iface := S.iface
  graph := S.graph
  invariant := S.invariant

/-- **The evidence of a specification** at an observation `v` (D5): positive part the graph,
negative part the declared negative evidence. Disjoint on the observations by `negEv_excl`. -/
def evidence (S : Spec γ) (v : γ) (hv : S.obs v) : EvidenceOn (Public S.dom S.iface) where
  pos ρ := S.graph ρ v
  neg ρ := S.negEv ρ v
  disj ρ _ hn hp := S.negEv_excl ρ v hv hn hp

/-- **D5.** The specification whose rules are complete: the declared negative evidence is the
graph's refutation, on the observations `obs` (by default every value). With the default, G1's
`graphEvidence` is its evidence (`evidence_ofComplete`). The query's sign is not read: both requests
of the result are made from it. -/
def ofComplete (A : Valuation → Prop) (q : Query γ) (obs : γ → Prop := fun _ => True) : Spec γ where
  dom := A
  iface := q.iface
  graph := q.graph
  invariant := q.invariant
  obs := obs
  negEv ρ v := ¬ q.graph ρ v
  negEv_invariant v _ _ hag hn hg := hn ((q.invariant v).iff hag |>.mpr hg)
  negEv_excl _ _ _ hn hg := hn hg

/-- **D5**: `graphEvidence` is an instance of the general evidence, definitionally. -/
theorem evidence_ofComplete (A : Valuation → Prop) (q : Query γ) (v : γ) :
    (ofComplete A q).evidence v trivial = graphEvidence A q v := rfl

/-- **D6, stated and not built.** "No result at ρ" is a request about the existence of an
observation in the graph, with its own declared negative evidence `negEv`. It is a different
specification, over `Unit`: a negative run of `S` is not a run of it (their types differ), and a
negative answer about one pair `(ρ, v)` says nothing about it (T3). -/
def noResult (S : Spec γ) (negEv : Valuation → Prop) (hinv : S.iface.Invariant negEv)
    (hexcl : ∀ ρ, negEv ρ → ¬ ∃ v, S.obs v ∧ S.graph ρ v) : Spec Unit where
  dom := S.dom
  iface := S.iface
  graph ρ _ := ∃ v, S.obs v ∧ S.graph ρ v
  invariant _ _ _ hag := fun ⟨v, ho, hg⟩ => ⟨v, ho, (S.invariant v).iff hag |>.mp hg⟩
  obs _ := True
  negEv ρ _ := negEv ρ
  negEv_invariant _ := hinv
  negEv_excl ρ _ _ hn := hexcl ρ hn

end Spec

/-- **A run of the request of sign `s` of `S`** (D1, D2): a set of results, indexed by the
specification and the sign. Every full result's value is an observation: a negative search is never
asked to produce a value outside `O`, and never returns one (T2). -/
structure Run (S : Spec γ) (s : Bool) where
  /-- The results of the run, full and gapped. -/
  results : Graph.Result γ → Prop
  /-- **D1.** Every full result is about an observation. -/
  obs_full : ∀ r, results r → r.gap = Option.none → S.obs r.value

namespace Run

variable {S : Spec γ} {s : Bool}

/-- The answer relation of a run at the observation `v` and the public valuation `ρ`: some full
result of the run's sign, with value `v`, is satisfied at an extension of `ρ` in the domain. For a
negative run this is R⁻. -/
def rel (r : Run S s) (v : γ) (ρ : Valuation) : Prop :=
  Rel S.dom S.iface (answersAt s r.results v) s ρ

/-- The relation of a run reads only the interface. -/
theorem rel_invariant (r : Run S s) (v : γ) : S.iface.Invariant (r.rel v) :=
  NegProjection.rel_invariant _ s

/-- A full result satisfied at an extension of `ρ` in the domain answers at `ρ`. -/
theorem rel_of_mem (r : Run S s) {res : Graph.Result γ} (hr : r.results res)
    (hg : res.gap = Option.none) {ρ σ : Valuation} (hA : S.dom σ) (hag : S.iface.Agree ρ σ)
    (hs : res.sat σ) : r.rel res.value ρ :=
  ⟨_, ⟨res, hr, hg, rfl, rfl⟩, rfl, σ, hA, hag, hs⟩

/-- An answer at `ρ` comes from a full result satisfied at an extension of `ρ` in the domain. -/
theorem rel_elim (r : Run S s) {v : γ} {ρ : Valuation} (h : r.rel v ρ) :
    ∃ res, r.results res ∧ res.gap = Option.none ∧ res.value = v ∧
      ∃ σ, S.dom σ ∧ S.iface.Agree ρ σ ∧ res.sat σ := by
  obtain ⟨_, ⟨res, hr, hg, hv, rfl⟩, _, σ, hA, hag, hs⟩ := h
  exact ⟨res, hr, hg, hv, σ, hA, hag, hs⟩

/-- The relation holds only at observations (D1): a full answer carries its value's proof. -/
theorem obs_of_rel (r : Run S s) {v : γ} {ρ : Valuation} (h : r.rel v ρ) : S.obs v := by
  obtain ⟨_, ⟨res, hr, hg, rfl, rfl⟩, _, _⟩ := h
  exact r.obs_full res hr hg

/-- The empty run of either sign: no results. -/
def empty (S : Spec γ) (s : Bool) : Run S s where
  results _ := False
  obs_full _ h := h.elim

theorem rel_empty (v : γ) (ρ : Valuation) : ¬ (empty S s).rel v ρ := by
  rintro ⟨_, ⟨_, h, _⟩, _⟩
  exact h

/-- The run of a round's report (G2's `RoundReport`): its results, given that every full one is
about an observation. The report's cuts stay beside it as events (D10): they are not results, so
they enter no answer relation of either sign. -/
def ofReport (rep : RoundReport γ) (h : ∀ r, rep.results r → r.gap = Option.none → S.obs r.value) :
    Run S s where
  results := rep.results
  obs_full := h

end Run

/-! ## NEG3.3: the three implications, as three claims (D3, D4) -/

section Claims

variable {S : Spec γ}

/-- **Negative soundness** (D3, first claim): R⁻ → E⁻. Every full answer of the negative run, at
every valuation of the domain that satisfies it, establishes the declared negative evidence at its
value. With `negEv_excl` it gives ¬G (`NegSound.not_graph`). About sign `false`. -/
def NegSound (r : Run S false) : Prop :=
  ∀ res, r.results res → res.gap = Option.none → ∀ σ, S.dom σ → res.sat σ → S.negEv σ res.value

/-- **Negative coverage of the rules** (D3, second claim): E⁻ → R⁻. At every observation and every
public valuation where the declared negative evidence holds, the negative run answers. About sign
`false`; it says nothing where E⁻ fails. -/
def NegCoversRules (r : Run S false) : Prop :=
  ∀ v, S.obs v → ∀ ρ, Public S.dom S.iface ρ → S.negEv ρ v → r.rel v ρ

/-- **Refutation completeness** (D3, third claim): ¬G → E⁻ on the observations. A property of the
specification's rules, not of a run. -/
def RefComplete (S : Spec γ) : Prop :=
  ∀ v, S.obs v → ∀ ρ, Public S.dom S.iface ρ → ¬ S.graph ρ v → S.negEv ρ v

/-- **The strong claim** (D4): ¬G → R⁻ on the observations, the literal dual of G1's `PosCovers`
against `graphEvidence`. It is **not** the definition of negative coverage: it holds only where
the rules are complete (`refutesAll_of`, E1), and it fails for an open predicate (E2). -/
def RefutesAll (r : Run S false) : Prop :=
  ∀ v, S.obs v → ∀ ρ, Public S.dom S.iface ρ → ¬ S.graph ρ v → r.rel v ρ

/-- Negative soundness at public valuations: R⁻ at `ρ` gives E⁻ at `ρ` (the private extension is
moved back by invariance). -/
theorem NegSound.negEv {r : Run S false} (hs : NegSound r) {v : γ} {ρ : Valuation}
    (h : r.rel v ρ) : S.negEv ρ v := by
  obtain ⟨_, ⟨res, hr, hg, rfl, rfl⟩, _, σ, hA, hag, hsat⟩ := h
  exact (S.negEv_invariant res.value).iff hag |>.mpr (hs res hr hg σ hA hsat)

/-- Negative soundness gives ¬G at every public valuation where the run answers. No observation
premise: a full answer is about an observation (D1). -/
theorem NegSound.not_graph {r : Run S false} (hs : NegSound r) {v : γ} {ρ : Valuation}
    (h : r.rel v ρ) : ¬ S.graph ρ v :=
  S.negEv_excl ρ v (r.obs_of_rel h) (hs.negEv h)

/-- Negative soundness is G1's `ResultsSound` for the negative request of the specification. -/
theorem NegSound.resultsSound {r : Run S false} (hs : NegSound r) :
    ResultsSound S.dom (S.query false) r.results :=
  ResultsSound.of_each fun res hr hg σ hA hsat =>
    S.negEv_excl σ res.value (r.obs_full res hr hg) (hs res hr hg σ hA hsat)

/-- **E1 (D4).** Coverage of the rules and refutation completeness give the strong claim. The only
statement of ¬G → R⁻ as a consequence. -/
theorem refutesAll_of {r : Run S false} (hc : NegCoversRules r) (hk : RefComplete S) :
    RefutesAll r :=
  fun v hv ρ hρ hng => hc v hv ρ hρ (hk v hv ρ hρ hng)

/-- The strong claim and soundness give back refutation completeness: where the rules are not
complete, no sound run meets the strong claim. -/
theorem refComplete_of_refutesAll {r : Run S false} (hs : NegSound r) (ha : RefutesAll r) :
    RefComplete S :=
  fun v hv ρ hρ hng => hs.negEv (ha v hv ρ hρ hng)

/-- The specification whose rules are complete (D5) is refutation complete. -/
theorem refComplete_ofComplete (A : Valuation → Prop) (q : Query γ) (obs : γ → Prop) :
    RefComplete (Spec.ofComplete A q obs) :=
  fun _ _ _ _ hng => hng

/-- The empty negative run is negatively sound, for every specification. -/
theorem negSound_empty : NegSound (Run.empty S false) :=
  fun _ h => h.elim

/-- **D7.** A negatively sound run of a specification whose graph is the union of branches `B`
excludes every branch where it answers. A complement of one branch is no complement of the union
unless it excludes the others too. -/
theorem NegSound.excl_branch {ι : Type} {B : ι → Valuation → γ → Prop}
    (hu : ∀ ρ v, S.graph ρ v ↔ ∃ i, B i ρ v) {r : Run S false} (hs : NegSound r) {v : γ}
    {ρ : Valuation} (h : r.rel v ρ) (i : ι) : ¬ B i ρ v :=
  fun hb => hs.not_graph h ((hu ρ v).mpr ⟨i, hb⟩)

/-- **An exact split** (E4): a positive and a negative run of one specification such that every
observation at every public valuation gets an answer of one sign. A property of the pair of runs,
stated apart from either run's soundness; a negatively sound run alone is an incomplete refutation
procedure, which may leave valuations with no answer of either sign. -/
def ExactSplit (p : Run S true) (n : Run S false) : Prop :=
  ∀ v, S.obs v → ∀ ρ, Public S.dom S.iface ρ → p.rel v ρ ∨ n.rel v ρ

/-- **A complement of `S`** (D3, D7): a negative run of `S` that is negatively sound and covers the
rules, of a specification whose rules are refutation complete. By `NegSound.excl_branch` it excludes
every branch of a union; a run of a specification of one branch is a run of another specification,
and is no complement of the union. -/
structure IsComplement (r : Run S false) : Prop where
  sound : NegSound r
  covers : NegCoversRules r
  complete : RefComplete S

/-- A complement meets the strong claim (E1). -/
theorem IsComplement.refutesAll {r : Run S false} (h : IsComplement r) : RefutesAll r :=
  refutesAll_of h.covers h.complete

/-- A complement, **given a decision of the graph as a premise**, answers every observation the
graph refutes: the graph holds, or the complement answers. Named for its premise (N6 of
doc/TASK-NEG4.md, formerly `IsComplement.decides`): it extracts no decider; the decision is supplied
by the caller. For bounds, the executable operation is the checked procedure (`Lin.compl`). -/
theorem IsComplement.graph_or_answer_of_decidable {r : Run S false} (h : IsComplement r) (v : γ)
    (hv : S.obs v)
    (ρ : Valuation) (hρ : Public S.dom S.iface ρ) (hdec : Decidable (S.graph ρ v)) :
    S.graph ρ v ∨ r.rel v ρ :=
  match hdec with
  | .isTrue hg => .inl hg
  | .isFalse hng => .inr (h.refutesAll v hv ρ hρ hng)

end Claims

/-! ## NEG3.6: one residual's validity against the family's coverage (D9, E5) -/

section Residual

variable {S : Spec γ} {s : Bool}

/-- **Graph validity of one result** (D9; named so by N1 of doc/TASK-NEG4.md): it is full, about an
observation, and its `sat` implies its sign of the graph at every valuation of the domain. A
property of the result alone: it says nothing about the other results of the family. For a negative
request it is a direct refutation of the graph, not a success of the declared negative rules:
evidence validity is `EvValid` (`KicsLean.NegCertified`). -/
def Valid (S : Spec γ) (s : Bool) (res : Graph.Result γ) : Prop :=
  res.gap = Option.none ∧ S.obs res.value ∧
    ∀ σ, S.dom σ → res.sat σ → Signed s (S.graph σ res.value)

/-- **A display** (D9): the answers shown as certified are graph-valid full results (direct
refutations of the graph, for a negative request; it yields no `NegSound`, and an evidence display
is `EvDisplay` in `KicsLean.NegCertified`); gapped results are
shown as diagnostics only; the unexplored remainder is a mark on the family (`Gap.incomplete`), not
on a certified alternative. -/
structure Display (S : Spec γ) (s : Bool) where
  /-- Shown as certified answers. -/
  answers : List (Graph.Result γ)
  /-- Each one is valid. -/
  valid : ∀ res ∈ answers, Valid S s res
  /-- Shown as diagnostics only (unresolved, uncertified residuals). -/
  diagnostics : List (Graph.Result γ)
  diag_gapped : ∀ res ∈ diagnostics, res.gap ≠ Option.none
  /-- The unexplored remainder of the family. -/
  remainder : List (Graph.Result γ)
  rem_marked : ∀ res ∈ remainder, res.gap = some Gap.incomplete

namespace Display

/-- The run of a display: its answers, diagnostics and remainder, all of them. -/
def run (d : Display S s) : Run S s where
  results res := res ∈ d.answers ∨ res ∈ d.diagnostics ∨ res ∈ d.remainder
  obs_full res h hg := by
    rcases h with h | h | h
    · exact (d.valid res h).2.1
    · exact absurd hg (d.diag_gapped res h)
    · rw [d.rem_marked res h] at hg; cases hg

/-- Only the shown answers enter the answer relation: a diagnostic or a marked remainder is never
an answer, of either sign (D9, D10). -/
theorem rel_answers (d : Display S s) {v : γ} {ρ : Valuation} (h : d.run.rel v ρ) :
    ∃ res ∈ d.answers, res.value = v ∧ Rel1 S.dom S.iface ⟨s, res.sat⟩ ρ := by
  obtain ⟨_, ⟨res, hr, hg, rfl, rfl⟩, _, h1⟩ := h
  rcases hr with hr | hr | hr
  · exact ⟨res, hr, rfl, h1⟩
  · exact absurd hg (d.diag_gapped res hr)
  · rw [d.rem_marked res hr] at hg; cases hg

/-- **E5, validity.** The answers of a display are sound against the graph: G1's `ResultsSound` for
the request of its sign. -/
theorem resultsSound (d : Display S s) : ResultsSound S.dom (S.query s) d.run.results :=
  ResultsSound.of_each fun res hr hg σ hA hsat => by
    rcases hr with hr | hr | hr
    · exact (d.valid res hr).2.2 σ hA hsat
    · exact absurd hg (d.diag_gapped res hr)
    · rw [d.rem_marked res hr] at hg; cases hg

end Display

end Residual

/-! ## Axioms (acceptance 1: no classical axiom in E1–E5) -/

/-- info: 'KicsLean.Complement.Spec.evidence_ofComplete' does not depend on any axioms -/
#guard_msgs in #print axioms Spec.evidence_ofComplete
/-- info: 'KicsLean.Complement.NegSound.not_graph' does not depend on any axioms -/
#guard_msgs in #print axioms NegSound.not_graph
/-- info: 'KicsLean.Complement.NegSound.resultsSound' does not depend on any axioms -/
#guard_msgs in #print axioms NegSound.resultsSound
/-- info: 'KicsLean.Complement.refutesAll_of' does not depend on any axioms -/
#guard_msgs in #print axioms refutesAll_of
/-- info: 'KicsLean.Complement.refComplete_of_refutesAll' does not depend on any axioms -/
#guard_msgs in #print axioms refComplete_of_refutesAll
/-- info: 'KicsLean.Complement.IsComplement.refutesAll' does not depend on any axioms -/
#guard_msgs in #print axioms IsComplement.refutesAll
/-- info: 'KicsLean.Complement.NegSound.excl_branch' does not depend on any axioms -/
#guard_msgs in #print axioms NegSound.excl_branch
/-- info: 'KicsLean.Complement.Display.rel_answers' does not depend on any axioms -/
#guard_msgs in #print axioms Display.rel_answers
/-- info: 'KicsLean.Complement.Display.resultsSound' does not depend on any axioms -/
#guard_msgs in #print axioms Display.resultsSound

end Complement

end KicsLean
