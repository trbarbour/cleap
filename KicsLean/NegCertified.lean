import KicsLean.Complement
theorem CleapLibraryModule.KicsLean.NegCertified.runtime : True := trivial

/-!
# KicsLean.NegCertified: what a certified negative answer is (step NEG4)

doc/TASK-NEG4.md (NEG4.1–NEG4.4; N1–N9; B1–B3, B5); doc/REVIEW-B8-V11-G2-NEG3-P13-S12-E7-V13.md
(its section on NEG3); doc/DESIGN.md D43. The statements of step NEG3 (`KicsLean.Complement`) are
unchanged; this module adds to them.

* **NEG4.1, two validities (N1–N4).** NEG3's `Valid` is *graph validity*: `sat` implies the sign of
  the graph. `EvValid` is *evidence validity*: `sat` implies the specification's evidence of that
  sign, the graph for a positive request and the declared negative evidence `negEv` for a negative
  one. An evidence-valid display (`EvDisplay`) yields `NegSound` of its run (`EvDisplay.negSound`,
  B1) and from that NEG3's graph guarantee (`EvDisplay.resultsSound`). A display of graph-valid
  answers (NEG3's `Display`, here also called `RefutationDisplay`) is a display of *direct
  refutations of the graph*: it yields no `NegSound` (tests, T1). The label is the type. Graph
  validity becomes evidence validity under `RefComplete` (`Valid.evValid_of_refComplete`, B2), and
  not otherwise. Satisfiability is apart from both (N4): a result whose `sat` is false is valid of
  both kinds; a display that claims a witness carries one (`Witness`, `EvDisplay.Witnessed`).
* **NEG4.3, exact decisions (N6).** `ExactDecision`: an exact split with positive and negative
  soundness. Its theorem (`ExactDecision.signed`, B3) gives, pointwise in `Prop`, the graph with a
  positive answer or its negation with a negative answer. Nothing here claims a decider.
* **NEG4.4, absence (N7–N9).** `Absent S ρ`: every observation at `ρ` is excluded. A request on
  `Spec.noResult`: a negatively sound answer of it establishes absence (`absent_of_answer`), by
  whatever proof the rule's exclusion has; no statement requires an exhaustive snapshot. The run of
  a specification's declared evidence (`Run.ofEvidence`) is sound and covers the rules. A
  specification with no negative rules gives no negative answer, whatever its graph
  (`NegSound.no_answer_of_noRules`, used for B5).
-/

namespace KicsLean

namespace Complement

open NegProjection Interface Graph

variable {γ : Type}

/-! ## NEG4.1: two validities (N1) -/

/-- The evidence of sign `s` of a specification: the graph for the positive request, the declared
negative evidence `E⁻` for the negative one. -/
def Spec.ev (S : Spec γ) : Bool → Valuation → γ → Prop
  | true => S.graph
  | false => S.negEv

/-- The evidence of either sign reads only the interface. -/
theorem Spec.ev_invariant (S : Spec γ) : ∀ (s : Bool) (v : γ), S.iface.Invariant (S.ev s · v)
  | true, v => S.invariant v
  | false, v => S.negEv_invariant v

/-- The evidence of a sign gives that sign of the graph on the observations. -/
theorem Spec.signed_of_ev (S : Spec γ) :
    ∀ {s : Bool} {ρ : Valuation} {v : γ}, S.obs v → S.ev s ρ v → Signed s (S.graph ρ v)
  | true, _, _, _, h => h
  | false, ρ, v, hv, h => S.negEv_excl ρ v hv h

/-- **Evidence validity of one result** (N1): it is full, about an observation, and its `sat`
implies the specification's evidence of its sign at every valuation of the domain: for a negative
request the declared negative evidence, for a positive one the graph. NEG3's `Valid` is *graph
validity*; this is the validity of evidence returned by the language. -/
def EvValid (S : Spec γ) (s : Bool) (res : Graph.Result γ) : Prop :=
  res.gap = Option.none ∧ S.obs res.value ∧ ∀ σ, S.dom σ → res.sat σ → S.ev s σ res.value

/-- Evidence validity gives graph validity. -/
theorem EvValid.valid {S : Spec γ} {s : Bool} {res : Graph.Result γ} (h : EvValid S s res) :
    Valid S s res :=
  ⟨h.1, h.2.1, fun σ hA hs => S.signed_of_ev h.2.1 (h.2.2 σ hA hs)⟩

/-- For the positive request the two validities are one. -/
theorem evValid_true_iff {S : Spec γ} {res : Graph.Result γ} : EvValid S true res ↔ Valid S true res :=
  ⟨EvValid.valid, fun h => h⟩

/-- **B2 (N3), the upgrade.** Under refutation completeness, graph validity of a negative result
gives evidence validity: each satisfying valuation of the domain is public (`public_of_mem`), and
there ¬G gives E⁻. Not otherwise (tests, T1). -/
theorem Valid.evValid_of_refComplete {S : Spec γ} {res : Graph.Result γ} (hk : RefComplete S)
    (h : Valid S false res) : EvValid S false res :=
  ⟨h.1, h.2.1, fun σ hA hs => hk res.value h.2.1 σ (public_of_mem S.iface hA) (h.2.2 σ hA hs)⟩

/-! ## NEG4.1: two displays (N2) -/

/-- **A display of direct refutations of the graph**: NEG3's `Display`, whose answers are graph
valid. For a negative request it certifies ¬G of each answer and yields no `NegSound` (tests, T1). -/
abbrev RefutationDisplay (S : Spec γ) (s : Bool) := Display S s

/-- **An evidence display** (N2): the answers shown as certified are evidence valid; diagnostics
and the remainder as in NEG3's `Display`. For a negative request, what it certifies is a success of
the declared negative rules. -/
structure EvDisplay (S : Spec γ) (s : Bool) where
  /-- Shown as certified answers. -/
  answers : List (Graph.Result γ)
  /-- Each one is evidence valid. -/
  valid : ∀ res ∈ answers, EvValid S s res
  /-- Shown as diagnostics only. -/
  diagnostics : List (Graph.Result γ)
  diag_gapped : ∀ res ∈ diagnostics, res.gap ≠ Option.none
  /-- The unexplored remainder of the family. -/
  remainder : List (Graph.Result γ)
  rem_marked : ∀ res ∈ remainder, res.gap = some Gap.incomplete

namespace EvDisplay

variable {S : Spec γ} {s : Bool}

/-- An evidence display, read as a display of direct graph refutations (forgets the evidence). -/
def toDisplay (d : EvDisplay S s) : RefutationDisplay S s where
  answers := d.answers
  valid res h := (d.valid res h).valid
  diagnostics := d.diagnostics
  diag_gapped := d.diag_gapped
  remainder := d.remainder
  rem_marked := d.rem_marked

/-- The run of an evidence display: its answers, diagnostics and remainder. -/
def run (d : EvDisplay S s) : Run S s := d.toDisplay.run

/-- Every full result of the run is an answer, with its evidence validity. -/
theorem evValid_of_full (d : EvDisplay S s) {res : Graph.Result γ} (hr : d.run.results res)
    (hg : res.gap = Option.none) : EvValid S s res := by
  rcases hr with hr | hr | hr
  · exact d.valid res hr
  · exact absurd hg (d.diag_gapped res hr)
  · rw [d.rem_marked res hr] at hg; cases hg

/-- **B1 (N2).** An evidence display of a negative request yields negative soundness of its run:
every shown answer, at every satisfying valuation of the domain, establishes the declared negative
evidence. -/
theorem negSound (d : EvDisplay S false) : NegSound d.run :=
  fun _ hr hg σ hA hs => (d.evValid_of_full hr hg).2.2 σ hA hs

/-- **B1, then the graph guarantee**: NEG3's `ResultsSound` for the negative request, derived from
`negSound` (`NegSound.resultsSound`). -/
theorem resultsSound (d : EvDisplay S false) : ResultsSound S.dom (S.query false) d.run.results :=
  d.negSound.resultsSound

/-- The graph guarantee for either sign, through the forgetful map. -/
theorem resultsSound' (d : EvDisplay S s) : ResultsSound S.dom (S.query s) d.run.results :=
  d.toDisplay.resultsSound

end EvDisplay

/-- **B2 for a display**: under refutation completeness a display of direct refutations is an
evidence display, answer for answer. -/
def Display.upgrade {S : Spec γ} (hk : RefComplete S) (d : RefutationDisplay S false) :
    EvDisplay S false where
  answers := d.answers
  valid res h := (d.valid res h).evValid_of_refComplete hk
  diagnostics := d.diagnostics
  diag_gapped := d.diag_gapped
  remainder := d.remainder
  rem_marked := d.rem_marked

/-! ## NEG4.1: satisfiability apart from validity (N4) -/

/-- **A witness of a result** (N4): a valuation of the domain that satisfies it, carried as data. -/
structure Witness (S : Spec γ) (res : Graph.Result γ) where
  σ : Valuation
  dom : S.dom σ
  sat : res.sat σ

/-- A result whose `sat` is false has no witness, whatever its validity. -/
theorem Witness.not_of_unsat {S : Spec γ} {res : Graph.Result γ} (h : ∀ σ, ¬ res.sat σ)
    (w : Witness S res) : False :=
  h w.σ w.sat

/-- A result whose `sat` is false is evidence valid vacuously, given it is full and about an
observation: validity of either kind says nothing about satisfiability. -/
theorem evValid_of_unsat {S : Spec γ} {s : Bool} {res : Graph.Result γ}
    (hg : res.gap = Option.none) (hv : S.obs res.value) (h : ∀ σ, ¬ res.sat σ) : EvValid S s res :=
  ⟨hg, hv, fun σ _ hs => absurd hs (h σ)⟩

/-- **A display that claims a witness carries one** (N4): one witness per shown answer. -/
def EvDisplay.Witnessed {S : Spec γ} {s : Bool} (d : EvDisplay S s) : Type :=
  ∀ res, res ∈ d.answers → Witness S res

/-- A witnessed answer answers at its witness. -/
theorem EvDisplay.Witnessed.rel {S : Spec γ} {s : Bool} {d : EvDisplay S s} (w : d.Witnessed)
    {res : Graph.Result γ} (h : res ∈ d.answers) : d.run.rel res.value (w res h).σ :=
  d.run.rel_of_mem (Or.inl h) (d.valid res h).1 (w res h).dom (Interface.Agree.refl _ _)
    (w res h).sat

/-! ## NEG4.3: exact decisions (N6) -/

section Exact

variable {S : Spec γ}

/-- **Positive soundness** of a positive run: every full answer, at every satisfying valuation of
the domain, establishes the graph at its value. The positive mirror of `NegSound`. -/
def PosSound (p : Run S true) : Prop :=
  ∀ res, p.results res → res.gap = Option.none → ∀ σ, S.dom σ → res.sat σ → S.graph σ res.value

/-- Positive soundness at public valuations: an answer at `ρ` gives the graph at `ρ`. -/
theorem PosSound.graph {p : Run S true} (hs : PosSound p) {v : γ} {ρ : Valuation}
    (h : p.rel v ρ) : S.graph ρ v := by
  obtain ⟨res, hr, hg, rfl, σ, hA, hag, hsat⟩ := p.rel_elim h
  exact (S.invariant res.value).iff hag |>.mpr (hs res hr hg σ hA hsat)

/-- **An exact decision** (N6): a positive and a negative run of one specification that split
every observation at every public valuation, each sound for its sign. -/
structure ExactDecision (p : Run S true) (n : Run S false) : Prop where
  split : ExactSplit p n
  pos : PosSound p
  neg : NegSound n

/-- **B3.** An exact decision gives, at every observation and public valuation, the graph with a
positive answer, or its negation with a negative answer. A statement in `Prop`: it extracts no
decider. -/
theorem ExactDecision.signed {p : Run S true} {n : Run S false} (h : ExactDecision p n) (v : γ)
    (hv : S.obs v) (ρ : Valuation) (hρ : Public S.dom S.iface ρ) :
    (p.rel v ρ ∧ S.graph ρ v) ∨ (n.rel v ρ ∧ ¬ S.graph ρ v) :=
  match h.split v hv ρ hρ with
  | .inl hp => .inl ⟨hp, h.pos.graph hp⟩
  | .inr hn => .inr ⟨hn, h.neg.not_graph hn⟩

/-- B3, the graph or its negation, pointwise. -/
theorem ExactDecision.graph_or_not {p : Run S true} {n : Run S false} (h : ExactDecision p n)
    (v : γ) (hv : S.obs v) (ρ : Valuation) (hρ : Public S.dom S.iface ρ) :
    S.graph ρ v ∨ ¬ S.graph ρ v :=
  (h.signed v hv ρ hρ).imp And.right And.right

/-- The two answers of an exact decision exclude each other. -/
theorem ExactDecision.not_both {p : Run S true} {n : Run S false} (h : ExactDecision p n)
    {v : γ} {ρ : Valuation} (hp : p.rel v ρ) (hn : n.rel v ρ) : False :=
  h.neg.not_graph hn (h.pos.graph hp)

end Exact

/-! ## NEG4.4: absence (N7–N9) -/

section Absence

variable {S : Spec γ}

/-- **Absence at `ρ`** (N7): every observation is excluded from the graph at `ρ`; the private
alternatives are accounted for because the graph quantifies over them. -/
def Absent (S : Spec γ) (ρ : Valuation) : Prop :=
  ∀ v, S.obs v → ¬ S.graph ρ v

/-- Absence is the negation of the positive proposition of `Spec.noResult`. -/
theorem absent_iff_not_noResult (negEv : Valuation → Prop) (hinv : S.iface.Invariant negEv)
    (hexcl : ∀ ρ, negEv ρ → ¬ ∃ v, S.obs v ∧ S.graph ρ v) (ρ : Valuation) :
    Absent S ρ ↔ ¬ (S.noResult negEv hinv hexcl).graph ρ () :=
  ⟨fun h ⟨v, hv, hg⟩ => h v hv hg, fun h v hv hg => h ⟨v, hv, hg⟩⟩

/-- **N7.** A negatively sound answer of the absence request establishes absence at the public
valuation where it answers. Which proof the rule's exclusion `hexcl` has (a snapshot with coverage,
an inversion, a checked contradiction) is not visible here. -/
theorem absent_of_answer {negEv : Valuation → Prop} {hinv : S.iface.Invariant negEv}
    {hexcl : ∀ ρ, negEv ρ → ¬ ∃ v, S.obs v ∧ S.graph ρ v}
    {r : Run (S.noResult negEv hinv hexcl) false} (hs : NegSound r) {ρ : Valuation}
    (h : r.rel () ρ) : Absent S ρ :=
  (absent_iff_not_noResult negEv hinv hexcl ρ).mpr (hs.not_graph h)

/-- **The run of the declared evidence** of a specification over `Unit` whose one value is an
observation: one result, whose residual is the declared negative evidence itself. -/
def Run.ofEvidence (S : Spec Unit) (ho : S.obs ()) : Run S false where
  results r := r = ⟨(), 0, fun σ => S.negEv σ (), Option.none⟩
  obs_full _ _ _ := ho

/-- The run of the declared evidence is negatively sound. -/
theorem negSound_ofEvidence (S : Spec Unit) (ho : S.obs ()) : NegSound (Run.ofEvidence S ho) := by
  rintro _ rfl - σ - hs
  exact hs

/-- The run of the declared evidence covers the rules. -/
theorem coversRules_ofEvidence (S : Spec Unit) (ho : S.obs ()) :
    NegCoversRules (Run.ofEvidence S ho) := by
  rintro ⟨⟩ - ρ ⟨σ, hA, hag⟩ hn
  exact (Run.ofEvidence S ho).rel_of_mem rfl rfl hA hag ((S.negEv_invariant ()).iff hag |>.mp hn)

/-- **The run of the declared evidence, at every observation** (step R1, Fable's ruling 1 item 2):
the generalisation of `Run.ofEvidence` to any specification. At each observation `v`, one full
result whose residual is the declared negative evidence at `v`. -/
def Run.ofNegEv (S : Spec γ) : Run S false where
  results r := ∃ v, S.obs v ∧ r = ⟨v, 0, fun σ => S.negEv σ v, Option.none⟩
  obs_full _ h _ := by obtain ⟨v, hv, rfl⟩ := h; exact hv

/-- The run of the declared evidence is negatively sound. -/
theorem negSound_ofNegEv (S : Spec γ) : NegSound (Run.ofNegEv S) := by
  rintro _ ⟨v, -, rfl⟩ - σ - hs
  exact hs

/-- The run of the declared evidence covers the rules. -/
theorem coversRules_ofNegEv (S : Spec γ) : NegCoversRules (Run.ofNegEv S) := by
  intro v hv ρ ⟨σ, hA, hag⟩ hn
  exact (Run.ofNegEv S).rel_of_mem (res := ⟨v, 0, fun σ => S.negEv σ v, Option.none⟩) ⟨v, hv, rfl⟩
    rfl hA hag ((S.negEv_invariant v).iff hag |>.mp hn)

/-- **N9, generally.** A specification with no negative rules (its declared negative evidence is
nowhere true) gives no negative answer from any negatively sound run, whatever its graph: an empty
search of the positive rules is no negative evidence. -/
theorem NegSound.no_answer_of_noRules (hno : ∀ ρ v, ¬ S.negEv ρ v) {r : Run S false}
    (hs : NegSound r) {v : γ} {ρ : Valuation} : ¬ r.rel v ρ :=
  fun h => hno ρ v (hs.negEv h)

end Absence

/-! ## Axioms (acceptance 1: no classical axiom in B1–B3, B5) -/

/-- info: 'KicsLean.Complement.EvDisplay.negSound' does not depend on any axioms -/
#guard_msgs in #print axioms EvDisplay.negSound
/-- info: 'KicsLean.Complement.EvDisplay.resultsSound' does not depend on any axioms -/
#guard_msgs in #print axioms EvDisplay.resultsSound
/-- info: 'KicsLean.Complement.Valid.evValid_of_refComplete' does not depend on any axioms -/
#guard_msgs in #print axioms Valid.evValid_of_refComplete
/-- info: 'KicsLean.Complement.ExactDecision.signed' does not depend on any axioms -/
#guard_msgs in #print axioms ExactDecision.signed
/-- info: 'KicsLean.Complement.absent_of_answer' does not depend on any axioms -/
#guard_msgs in #print axioms absent_of_answer
/-- info: 'KicsLean.Complement.NegSound.no_answer_of_noRules' does not depend on any axioms -/
#guard_msgs in #print axioms NegSound.no_answer_of_noRules

end Complement

end KicsLean
