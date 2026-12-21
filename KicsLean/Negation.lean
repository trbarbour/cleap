import KicsLean.SortedModel
theorem CleapLibraryModule.KicsLean.Negation.runtime : True := trivial

/-!
# KicsLean.Negation: evidence for two polarities, and its laws (steps NEG1, NEG2)

doc/TASK-NEG1.md (W1–W11, L1–L12); doc/TASK-NEG2.md (Y1–Y5, H1–H3); doc/NEGATION.md;
doc/DESIGN.md D39, D41, D43, L15.

A relation answers two requests: one for positive evidence and one for negative evidence.
Here evidence is a **proposition on valuations**, one per polarity, over a domain of
valuations (step NEG2, Y1); the public form is a typing context (W1), whose domain is its
admissible valuations: coherent, and well-typed in the context (D39). The two exclude each
other at every valuation of the domain. Either may be absent, and both may be: the goal is then *undetermined*
(W3), which is a fact about the evidence, not a third value.

This module fixes the vocabulary of D43 and nothing of how evidence is produced: no statement
mentions an order, a cost, a multiplicity or a bound (W4, test C4 of the brief).

* `EvidenceOn A`, the three operations `and`, `or`, `not` (W2) and their disjointness (L1).
* Involution and both dualities, as equalities of evidence (L2); undetermined goals (L3).
* Soundness against a source proposition, preserved by the operations (W5, L4); exactness and
  the two halves of logical completeness, registered apart (W7, W8); what each half becomes
  under strong negation (W11, L5); splitting a refuted conjunction (W10, L6); why the positive
  meaning of `~P` is `P`'s negative evidence and not any refutation (W6, L7).
* Growth of an open predicate (W9); emptiness (L11, L12).
* Step NEG2: the index by a predicate, restriction transporting each claim along inclusion,
  and the witness check of an inhabited domain (Y1, Y3, H1); the splitting lemma, the weak
  excluded middle as a second route to it, and both directions of the reverse polarity (Y4,
  Y5, H2). The answer relation and the projection theorem are in `KicsLean/NegProjection.lean`.

The examples (Fred, Tweety, `Even`, the scope pair and the coin) are in
`Cleap/Tests/Negation.lean`.
-/

namespace KicsLean

/-! ## NEG1.1, NEG2.1: evidence pairs over a domain of valuations (W1, W2, L1; Y1, H1) -/

/-- The valuations at which evidence is compared (D39): coherent, and well-typed in `Γ`. -/
def Admissible (Γ : TypingCtx) (σ : Valuation) : Prop :=
  Coherent σ ∧ WellTypedValuation Γ σ

/-- Evidence for a goal over a domain `A` of valuations (Y1, step NEG2; W1): a positive and a
negative proposition on valuations, which no valuation of `A` satisfies together. Nothing here
says how either is established. Every law of this module uses the domain only through `disj`,
so each is stated once, for any domain; the public form is `Evidence Γ`. -/
structure EvidenceOn (A : Valuation → Prop) where
  /-- Positive evidence at a valuation. -/
  pos : Valuation → Prop
  /-- Negative evidence at a valuation. -/
  neg : Valuation → Prop
  /-- The two exclude each other at every valuation of the domain (D43). -/
  disj : ∀ σ, A σ → neg σ → pos σ → False

/-- Evidence over the typing context `Γ` (W1), the ordinary public form (Y1): evidence over the
admissible valuations of `Γ`, coherent and well-typed (D39). -/
abbrev Evidence (Γ : TypingCtx) := EvidenceOn (Admissible Γ)

namespace EvidenceOn

variable {A : Valuation → Prop}

/-- Conjunction (W2): both positive, or either negative. -/
def and (P Q : EvidenceOn A) : EvidenceOn A where
  pos σ := P.pos σ ∧ Q.pos σ
  neg σ := P.neg σ ∨ Q.neg σ
  disj σ ha hn hp := hn.elim (fun h => P.disj σ ha h hp.1) (fun h => Q.disj σ ha h hp.2)

/-- Disjunction (W2): either positive, or both negative. It is logical: a shared
nondeterministic choice has its own scope and identity and is not this operation. -/
def or (P Q : EvidenceOn A) : EvidenceOn A where
  pos σ := P.pos σ ∨ Q.pos σ
  neg σ := P.neg σ ∧ Q.neg σ
  disj σ ha hn hp := hp.elim (fun h => P.disj σ ha hn.1 h) (fun h => Q.disj σ ha hn.2 h)

/-- Strong negation (W2): the two requests swapped. -/
def not (P : EvidenceOn A) : EvidenceOn A where
  pos := P.neg
  neg := P.pos
  disj σ ha hn hp := P.disj σ ha hp hn

@[inherit_doc] prefix:max "~" => EvidenceOn.not

/-- No evidence of either polarity at any valuation. -/
def empty (A : Valuation → Prop) : EvidenceOn A where
  pos _ := False
  neg _ := False
  disj _ _ h _ := h

/-- L1: each operation's result is disjoint at every admissible valuation. The field `disj`
of the three definitions above is the proof; these restate it for each. -/
theorem and_disjoint (P Q : EvidenceOn A) {σ : Valuation} (ha : A σ) :
    ¬ ((P.and Q).neg σ ∧ (P.and Q).pos σ) := fun h => (P.and Q).disj σ ha h.1 h.2

theorem or_disjoint (P Q : EvidenceOn A) {σ : Valuation} (ha : A σ) :
    ¬ ((P.or Q).neg σ ∧ (P.or Q).pos σ) := fun h => (P.or Q).disj σ ha h.1 h.2

theorem not_disjoint (P : EvidenceOn A) {σ : Valuation} (ha : A σ) :
    ¬ ((~P).neg σ ∧ (~P).pos σ) := fun h => (~P).disj σ ha h.1 h.2

/-! ## NEG1.2: the laws (W4, L2, L3) -/

/-- L2: strong negation is an involution, as an equality of evidence. -/
theorem not_not (P : EvidenceOn A) : ~(~P) = P := rfl

/-- L2: the dual of a conjunction. -/
theorem not_and (P Q : EvidenceOn A) : ~(P.and Q) = (~P).or (~Q) := rfl

/-- L2: the dual of a disjunction. -/
theorem not_or (P Q : EvidenceOn A) : ~(P.or Q) = (~P).and (~Q) := rfl

/-- Undetermined at `σ` (W3): neither polarity has evidence. -/
def Undet (P : EvidenceOn A) (σ : Valuation) : Prop := ¬ P.pos σ ∧ ¬ P.neg σ

/-- L3: an undetermined goal leaves its excluded middle undetermined. -/
theorem undet_em {P : EvidenceOn A} {σ : Valuation} (h : P.Undet σ) : (P.or (~P)).Undet σ :=
  ⟨fun hp => hp.elim h.1 h.2, fun hn => h.2 hn.1⟩

/-- L3: an undetermined goal leaves its contradiction undetermined. -/
theorem undet_contra {P : EvidenceOn A} {σ : Valuation} (h : P.Undet σ) :
    (P.and (~P)).Undet σ :=
  ⟨fun hp => h.1 hp.1, fun hn => hn.elim h.2 h.1⟩

/-- L3: the positive side of a contradiction holds at no admissible valuation. Lean refutes
it; that refutation is not negative evidence (`undet_contra`). -/
theorem contra_pos_false (P : EvidenceOn A) {σ : Valuation} (ha : A σ) :
    ¬ (P.and (~P)).pos σ := fun h => P.disj σ ha h.2 h.1

/-! ## NEG1.3: soundness, exactness, completeness (W5–W8, W10, W11; L4–L7) -/

/-- Soundness against a source proposition (W5, L15), stated without any account of how the
evidence is produced: positive evidence implies `G`, negative evidence implies `¬ G`, at every
admissible valuation. -/
def Sound (P : EvidenceOn A) (G : Valuation → Prop) : Prop :=
  ∀ σ, A σ → (P.pos σ → G σ) ∧ (P.neg σ → ¬ G σ)

/-- L4: soundness is preserved by conjunction. -/
theorem Sound.and {P Q : EvidenceOn A} {G H : Valuation → Prop} (hP : P.Sound G)
    (hQ : Q.Sound H) : (P.and Q).Sound (fun σ => G σ ∧ H σ) := fun σ ha =>
  ⟨fun hp => ⟨(hP σ ha).1 hp.1, (hQ σ ha).1 hp.2⟩,
   fun hn hg => hn.elim (fun h => (hP σ ha).2 h hg.1) (fun h => (hQ σ ha).2 h hg.2)⟩

/-- L4: soundness is preserved by disjunction. -/
theorem Sound.or {P Q : EvidenceOn A} {G H : Valuation → Prop} (hP : P.Sound G)
    (hQ : Q.Sound H) : (P.or Q).Sound (fun σ => G σ ∨ H σ) := fun σ ha =>
  ⟨fun hp => hp.elim (fun h => .inl ((hP σ ha).1 h)) (fun h => .inr ((hQ σ ha).1 h)),
   fun hn hg => hg.elim ((hP σ ha).2 hn.1) ((hQ σ ha).2 hn.2)⟩

/-- L4: soundness is preserved by strong negation, against `¬ G`. -/
theorem Sound.not {P : EvidenceOn A} {G : Valuation → Prop} (hP : P.Sound G) :
    (~P).Sound (fun σ => ¬ G σ) := fun σ ha =>
  ⟨(hP σ ha).2, fun hn hg => hg ((hP σ ha).1 hn)⟩

/-- An exact positive reading (W8): positive evidence is `G`. -/
def Exact (P : EvidenceOn A) (G : Valuation → Prop) : Prop :=
  ∀ σ, A σ → (P.pos σ ↔ G σ)

/-- Logical completeness, positive half (W7): `G` implies positive evidence. Registered only
when proved, and apart from the negative half. -/
def PosComplete (P : EvidenceOn A) (G : Valuation → Prop) : Prop :=
  ∀ σ, A σ → G σ → P.pos σ

/-- Logical completeness, negative half (W7): `¬ G` implies negative evidence. -/
def NegComplete (P : EvidenceOn A) (G : Valuation → Prop) : Prop :=
  ∀ σ, A σ → ¬ G σ → P.neg σ

/-- Exactness is the positive half of soundness together with positive completeness. -/
theorem exact_iff {P : EvidenceOn A} {G : Valuation → Prop} :
    P.Exact G ↔ (∀ σ, A σ → P.pos σ → G σ) ∧ P.PosComplete G :=
  ⟨fun h => ⟨fun σ ha => (h σ ha).1, fun σ ha => (h σ ha).2⟩,
   fun h σ ha => ⟨h.1 σ ha, h.2 σ ha⟩⟩

/-- L5: exactness is preserved by conjunction. -/
theorem Exact.and {P Q : EvidenceOn A} {G H : Valuation → Prop} (hP : P.Exact G)
    (hQ : Q.Exact H) : (P.and Q).Exact (fun σ => G σ ∧ H σ) := fun σ ha =>
  and_congr (hP σ ha) (hQ σ ha)

/-- L5: exactness is preserved by disjunction. -/
theorem Exact.or {P Q : EvidenceOn A} {G H : Valuation → Prop} (hP : P.Exact G)
    (hQ : Q.Exact H) : (P.or Q).Exact (fun σ => G σ ∨ H σ) := fun σ ha =>
  or_congr (hP σ ha) (hQ σ ha)

/-- L5: under strong negation, exactness of `P` gives exactly this: `~P`'s negative evidence
is `G`. -/
theorem Exact.not_neg {P : EvidenceOn A} {G : Valuation → Prop} (hP : P.Exact G) :
    ∀ σ, A σ → ((~P).neg σ ↔ G σ) := hP

/-- L5 (W11): the positive completeness of `~P` against `¬ G` is the negative completeness of
`P` against `G`. -/
theorem posComplete_not_iff {P : EvidenceOn A} {G : Valuation → Prop} :
    (~P).PosComplete (fun σ => ¬ G σ) ↔ P.NegComplete G := Iff.rfl

/-- L5 (W11): the negative completeness of `~P` against `¬ G` is `¬¬ G → P.pos`. -/
theorem negComplete_not_iff {P : EvidenceOn A} {G : Valuation → Prop} :
    (~P).NegComplete (fun σ => ¬ G σ) ↔ ∀ σ, A σ → ¬¬ G σ → P.pos σ := Iff.rfl

/-- `G` is stable at every admissible valuation: double negation can be removed there. -/
def Stable (A : Valuation → Prop) (G : Valuation → Prop) : Prop :=
  ∀ σ, A σ → ¬¬ G σ → G σ

/-- A decidable proposition is stable, with no axiom. -/
theorem stable_of_decidable {G : Valuation → Prop} [∀ σ, Decidable (G σ)] : Stable A G :=
  fun σ _ h => if hg : G σ then hg else absurd hg h

/-- L5 (W11): with stability of `G` as an explicit hypothesis, positive completeness of `P`
gives the negative completeness of `~P` against `¬ G`. No classical axiom supplies it. -/
theorem PosComplete.not_neg {P : EvidenceOn A} {G : Valuation → Prop} (hP : P.PosComplete G)
    (hs : Stable A G) : (~P).NegComplete (fun σ => ¬ G σ) := fun σ ha h =>
  hP σ ha (hs σ ha h)

/-- L5, the decidable case. -/
theorem PosComplete.not_neg_of_decidable {P : EvidenceOn A} {G : Valuation → Prop}
    [∀ σ, Decidable (G σ)] (hP : P.PosComplete G) : (~P).NegComplete (fun σ => ¬ G σ) :=
  hP.not_neg stable_of_decidable

/-- Exact positive evidence and no negative evidence: `pos := G`. The instance of L5 that shows
stability is needed. -/
def ofPos (A : Valuation → Prop) (G : Valuation → Prop) : EvidenceOn A where
  pos := G
  neg _ := False
  disj _ _ h _ := h

theorem ofPos_exact (G : Valuation → Prop) : (ofPos A G).Exact G := fun _ _ => Iff.rfl

/-- L5: for `ofPos A G`, the negative completeness of the negation against `¬ G` is exactly
stability of `G`. So it holds for every `G` only if double negation can be removed from every
such proposition: the hypothesis of `PosComplete.not_neg` can't be dropped without a classical
principle. -/
theorem ofPos_not_negComplete_iff (G : Valuation → Prop) :
    (~(ofPos A G)).NegComplete (fun σ => ¬ G σ) ↔ Stable A G := Iff.rfl

/-- L6 (W10): the split of a refuted conjunction at one admissible valuation. It needs a
decision of `G` there **and** the negative completeness of both operands; from these, a
refutation of `G ∧ H` gives negative evidence for the conjunction. -/
theorem neg_and_of_refuted {P Q : EvidenceOn A} {G H : Valuation → Prop} {σ : Valuation}
    (ha : A σ) (hdec : G σ ∨ ¬ G σ) (hP : P.NegComplete G) (hQ : Q.NegComplete H)
    (h : ¬ (G σ ∧ H σ)) : (P.and Q).neg σ :=
  hdec.elim (fun hg => .inr (hQ σ ha (fun hh => h ⟨hg, hh⟩))) (fun hg => .inl (hP σ ha hg))

/-- W10: a certified joint refutation of a conjunction, kept as a proof of `¬ (G ∧ H)` at every
admissible valuation. It is not negative evidence, and the strong dual is not changed to accept
it (`refutation_not_neg` in the tests). -/
def JointRefutation (A : Valuation → Prop) (G H : Valuation → Prop) : Prop :=
  ∀ σ, A σ → ¬ (G σ ∧ H σ)

/-- L7 (W6): the rejected reading of a strong negation, where its positive meaning is any
refutation of the source proposition. Its disjointness needs `P` sound. -/
def weakNot (P : EvidenceOn A) (G : Valuation → Prop) (hP : P.Sound G) : EvidenceOn A where
  pos σ := ¬ G σ
  neg := P.pos
  disj σ ha hn hp := hp ((hP σ ha).1 hn)

/-- The rejected reading is sound against `¬ G`, so soundness alone doesn't exclude it. -/
theorem weakNot_sound (P : EvidenceOn A) (G : Valuation → Prop) (hP : P.Sound G) :
    (weakNot P G hP).Sound (fun σ => ¬ G σ) := fun σ ha =>
  ⟨id, fun hn hg => hg ((hP σ ha).1 hn)⟩

/-- L7: under the rejected reading, the swap of requests fails at an admissible valuation where
`G` is false and `P` has no negative evidence (an open predicate whose refutation no rule
produces): the negation has positive evidence, `P` no negative evidence. -/
theorem weakNot_swap_fails (P : EvidenceOn A) (G : Valuation → Prop) (hP : P.Sound G)
    {σ : Valuation} (hg : ¬ G σ) (hn : ¬ P.neg σ) :
    (weakNot P G hP).pos σ ∧ ¬ P.neg σ := ⟨hg, hn⟩

/-- L7: and involution fails where `G` holds and `P` has no positive evidence: negating twice
gives positive evidence that `P` lacks. -/
theorem weakNot_involution_fails (P : EvidenceOn A) (G : Valuation → Prop) (hP : P.Sound G)
    {σ : Valuation} (hg : G σ) (hp : ¬ P.pos σ) :
    (weakNot (weakNot P G hP) (fun σ => ¬ G σ) (weakNot_sound P G hP)).pos σ ∧ ¬ P.pos σ :=
  ⟨fun h => h hg, hp⟩

/-! ## Completeness of compounds (W7, W10, W11) -/

/-- The positive half for a conjunction, from both operands'. -/
theorem PosComplete.and {P Q : EvidenceOn A} {G H : Valuation → Prop} (hP : P.PosComplete G)
    (hQ : Q.PosComplete H) : (P.and Q).PosComplete (fun σ => G σ ∧ H σ) := fun σ ha h =>
  ⟨hP σ ha h.1, hQ σ ha h.2⟩

/-- The positive half for a disjunction, from both operands'. -/
theorem PosComplete.or {P Q : EvidenceOn A} {G H : Valuation → Prop} (hP : P.PosComplete G)
    (hQ : Q.PosComplete H) : (P.or Q).PosComplete (fun σ => G σ ∨ H σ) := fun σ ha h =>
  h.elim (fun h => .inl (hP σ ha h)) (fun h => .inr (hQ σ ha h))

/-- The negative half for a disjunction, from both operands': `¬ (G ∨ H)` gives both
refutations with no decision. -/
theorem NegComplete.or {P Q : EvidenceOn A} {G H : Valuation → Prop} (hP : P.NegComplete G)
    (hQ : Q.NegComplete H) : (P.or Q).NegComplete (fun σ => G σ ∨ H σ) := fun σ ha h =>
  ⟨hP σ ha (fun hg => h (.inl hg)), hQ σ ha (fun hh => h (.inr hh))⟩

/-- The negative half for a conjunction needs, beside both operands' halves, a decision of the
first source at each admissible valuation (W10; `neg_and_of_refuted`). -/
theorem NegComplete.and {P Q : EvidenceOn A} {G H : Valuation → Prop}
    (hdec : ∀ σ, A σ → G σ ∨ ¬ G σ) (hP : P.NegComplete G)
    (hQ : Q.NegComplete H) : (P.and Q).NegComplete (fun σ => G σ ∧ H σ) := fun σ ha h =>
  neg_and_of_refuted ha (hdec σ ha) hP hQ h

/-! ## NEG2.2: the splitting lemma and the reverse polarity (Y4, Y5, H2) -/

/-- H2 (Y4): at one valuation of the domain, with both operands sound and negatively complete
there, negative completeness of the conjunction at that valuation **is** the local splitting
law. Forward: the conjunction's negative evidence names one operand, whose soundness refutes
its side. Backward: split, and apply that side's completeness. -/
theorem negComplete_and_iff {P Q : EvidenceOn A} {G H : Valuation → Prop} {σ : Valuation}
    (sp : P.neg σ → ¬ G σ) (sq : Q.neg σ → ¬ H σ) (cp : ¬ G σ → P.neg σ)
    (cq : ¬ H σ → Q.neg σ) :
    (¬ (G σ ∧ H σ) → (P.and Q).neg σ) ↔ (¬ (G σ ∧ H σ) → ¬ G σ ∨ ¬ H σ) :=
  ⟨fun h r => (h r).elim (fun hn => .inl (sp hn)) (fun hn => .inr (sq hn)),
   fun h r => (h r).elim (fun hg => .inl (cp hg)) (fun hh => .inr (cq hh))⟩

/-- H2, over the whole domain: for sound and negatively complete operands, negative
completeness of the conjunction is the splitting law at every valuation of the domain. -/
theorem NegComplete.and_iff {P Q : EvidenceOn A} {G H : Valuation → Prop} (sP : P.Sound G)
    (sQ : Q.Sound H) (cP : P.NegComplete G) (cQ : Q.NegComplete H) :
    (P.and Q).NegComplete (fun σ => G σ ∧ H σ) ↔
      ∀ σ, A σ → ¬ (G σ ∧ H σ) → ¬ G σ ∨ ¬ H σ :=
  ⟨fun h σ ha => (negComplete_and_iff (sP σ ha).2 (sQ σ ha).2 (cP σ ha) (cQ σ ha)).1 (h σ ha),
   fun h σ ha => (negComplete_and_iff (sP σ ha).2 (sQ σ ha).2 (cP σ ha) (cQ σ ha)).2 (h σ ha)⟩

/-- H2 (Y4): a local weak excluded middle for one side splits a refuted conjunction. In the
second case `H` would turn the refutation into `¬ G`, contradicting `¬¬ G`. No decision of
either side is used, and the disjunction is not postulated in general. -/
theorem split_of_wem {G H : Prop} (w : ¬ G ∨ ¬¬ G) (r : ¬ (G ∧ H)) : ¬ G ∨ ¬ H :=
  w.elim .inl (fun hnn => .inr (fun hh => hnn (fun hg => r ⟨hg, hh⟩)))

/-- A decision of one side is a weak excluded middle for it: the route of `NegComplete.and`
is an instance of the second route. -/
theorem wem_of_decision {G : Prop} (d : G ∨ ¬ G) : ¬ G ∨ ¬¬ G :=
  d.elim (fun hg => .inr (fun hn => hn hg)) .inl

/-- The negative half for a conjunction, by the second route (Y4): a weak excluded middle of
the first source at each valuation of the domain, in place of a decision. -/
theorem NegComplete.and_of_wem {P Q : EvidenceOn A} {G H : Valuation → Prop}
    (hw : ∀ σ, A σ → ¬ G σ ∨ ¬¬ G σ) (hP : P.NegComplete G) (hQ : Q.NegComplete H) :
    (P.and Q).NegComplete (fun σ => G σ ∧ H σ) := fun σ ha h =>
  (split_of_wem (hw σ ha) h).elim (fun hg => .inl (hP σ ha hg)) (fun hh => .inr (hQ σ ha hh))

/-- H2 (Y5), reverse polarity, first direction: at a valuation, the negative completeness of
`~P` against `¬ G` (`¬¬ G → P.pos`, `negComplete_not_iff`) and the positive half of `P`'s
soundness give stability of `G` there. -/
theorem stable_of_negComplete_not {P : EvidenceOn A} {G : Valuation → Prop} {σ : Valuation}
    (s : P.pos σ → G σ) (c : ¬¬ G σ → P.pos σ) : ¬¬ G σ → G σ := fun h => s (c h)

/-- H2 (Y5), reverse polarity, second direction: stability and positive completeness at a
valuation give the negative completeness of `~P` against `¬ G` there. -/
theorem negComplete_not_of_stable {P : EvidenceOn A} {G : Valuation → Prop} {σ : Valuation}
    (st : ¬¬ G σ → G σ) (c : G σ → P.pos σ) : ¬¬ G σ → P.pos σ := fun h => c (st h)

/-- H2 (Y5): for `P` sound and positively complete at a valuation, the negative completeness of
`~P` against `¬ G` there is exactly stability of `G` there. So a claim of positive completeness
against a doubly negated source asks for stability, which the normalised program does not
show. -/
theorem negComplete_not_iff_stable {P : EvidenceOn A} {G : Valuation → Prop} {σ : Valuation}
    (s : P.pos σ → G σ) (c : G σ → P.pos σ) : (¬¬ G σ → P.pos σ) ↔ (¬¬ G σ → G σ) :=
  ⟨stable_of_negComplete_not s, fun st => negComplete_not_of_stable st c⟩

/-- Y5: normalising polarity loses nothing on the evidence: two swaps are the identity, by
definition (`not_not`), at every domain. -/
theorem not_not_pos (P : EvidenceOn A) : (~(~P)).pos = P.pos := rfl

/-! ## Changing the domain (Y1, H1) -/

/-- Restriction (Y1, H1): evidence over `A` is evidence over any smaller domain `A'`; only the
domain enters the definition. NEG1's change of typing context is the instance
`A := Admissible Γ`, `A' := Admissible Γ'`. -/
def restrict {A' : Valuation → Prop} (h : ∀ σ, A' σ → A σ) (P : EvidenceOn A) :
    EvidenceOn A' where
  pos := P.pos
  neg := P.neg
  disj σ ha := P.disj σ (h σ ha)

/-- The three operations commute with a change of context. -/
theorem restrict_and {A' : Valuation → Prop} (h : ∀ σ, A' σ → A σ)
    (P Q : EvidenceOn A) : (P.and Q).restrict h = (P.restrict h).and (Q.restrict h) := rfl

theorem restrict_or {A' : Valuation → Prop} (h : ∀ σ, A' σ → A σ)
    (P Q : EvidenceOn A) : (P.or Q).restrict h = (P.restrict h).or (Q.restrict h) := rfl

theorem restrict_not {A' : Valuation → Prop} (h : ∀ σ, A' σ → A σ)
    (P : EvidenceOn A) : (~P).restrict h = ~(P.restrict h) := rfl

/-- Soundness survives a change of context. -/
theorem Sound.restrict {A' : Valuation → Prop} (h : ∀ σ, A' σ → A σ)
    {P : EvidenceOn A} {G : Valuation → Prop} (hP : P.Sound G) : (P.restrict h).Sound G :=
  fun σ ha => hP σ (h σ ha)

/-- Exactness survives restriction (H1): theorems move along inclusion of domains. -/
theorem Exact.restrict {A' : Valuation → Prop} (h : ∀ σ, A' σ → A σ) {P : EvidenceOn A}
    {G : Valuation → Prop} (hP : P.Exact G) : (P.restrict h).Exact G :=
  fun σ ha => hP σ (h σ ha)

/-- Positive completeness survives restriction (H1). -/
theorem PosComplete.restrict {A' : Valuation → Prop} (h : ∀ σ, A' σ → A σ) {P : EvidenceOn A}
    {G : Valuation → Prop} (hP : P.PosComplete G) : (P.restrict h).PosComplete G :=
  fun σ ha => hP σ (h σ ha)

/-- Negative completeness survives restriction (H1). -/
theorem NegComplete.restrict {A' : Valuation → Prop} (h : ∀ σ, A' σ → A σ) {P : EvidenceOn A}
    {G : Valuation → Prop} (hP : P.NegComplete G) : (P.restrict h).NegComplete G :=
  fun σ ha => hP σ (h σ ha)

/-- Stability survives restriction (H1). -/
theorem Stable.restrict {A' : Valuation → Prop} (h : ∀ σ, A' σ → A σ) {G : Valuation → Prop}
    (hs : Stable A G) : Stable A' G := fun σ ha => hs σ (h σ ha)

/-- Restriction to the same domain is the identity, by definition. -/
theorem restrict_id (P : EvidenceOn A) : P.restrict (fun _ h => h) = P := rfl

/-- Two restrictions are one, by definition. -/
theorem restrict_restrict {A' A'' : Valuation → Prop} (h : ∀ σ, A' σ → A σ)
    (h' : ∀ σ, A'' σ → A' σ) (P : EvidenceOn A) :
    (P.restrict h).restrict h' = P.restrict (fun σ ha => h σ (h' σ ha)) := rfl

/-- The public form (H1): restricting to more assumptions is restriction to the conjunction of
the admissible valuations with them. -/
def assume {Γ : TypingCtx} (B : Valuation → Prop) (P : Evidence Γ) :
    EvidenceOn (fun σ => Admissible Γ σ ∧ B σ) :=
  P.restrict fun _ h => h.1

/-! ## An inhabited domain (Y3) -/

/-- Y3: the domain has a valuation. Every implication over an empty domain holds, so a claim
of a witness checks this separately. -/
def HasValuation (A : Valuation → Prop) : Prop := ∃ σ, A σ

/-- Y3: a claim of a witness for positive evidence: a valuation of the domain with positive
evidence there. It includes `HasValuation A`, which no law of this module supplies. -/
def Witnessed (P : EvidenceOn A) : Prop := ∃ σ, A σ ∧ P.pos σ

theorem Witnessed.inhabited {P : EvidenceOn A} (h : P.Witnessed) : HasValuation A :=
  h.elim fun σ h => ⟨σ, h.1⟩

/-- Y3: over an empty domain, no witness claim holds. -/
theorem not_witnessed_of_empty {P : EvidenceOn A} (h : ∀ σ, ¬ A σ) : ¬ P.Witnessed :=
  fun ⟨σ, ha, _⟩ => h σ ha

/-- Y3: over an empty domain every soundness claim holds, against every source and its
negation at once. -/
theorem sound_of_empty {P : EvidenceOn A} (h : ∀ σ, ¬ A σ) (G : Valuation → Prop) :
    P.Sound G := fun σ ha => absurd ha (h σ)

/-! ## Growth of an open predicate (W9) -/

/-- Add rules to evidence: more positive and more negative evidence. Disjointness after the
addition is a hypothesis (`hcons`): the assumptions must stay consistent. -/
def extend (P : EvidenceOn A) (pos' neg' : Valuation → Prop)
    (hcons : ∀ σ, A σ → (P.neg σ ∨ neg' σ) → (P.pos σ ∨ pos' σ) → False) :
    EvidenceOn A where
  pos σ := P.pos σ ∨ pos' σ
  neg σ := P.neg σ ∨ neg' σ
  disj := hcons

/-- W9: every earlier piece of evidence is kept, positive and negative. -/
theorem extend_keeps (P : EvidenceOn A) (pos' neg' : Valuation → Prop) (hcons) (σ : Valuation) :
    (P.pos σ → (P.extend pos' neg' hcons).pos σ) ∧
      (P.neg σ → (P.extend pos' neg' hcons).neg σ) :=
  ⟨.inl, .inl⟩

/-- W9: the extension is sound when `P` and the added rules are. -/
theorem Sound.extend {P : EvidenceOn A} {G : Valuation → Prop} (hP : P.Sound G)
    {pos' neg' : Valuation → Prop} (hpos : ∀ σ, A σ → pos' σ → G σ)
    (hneg : ∀ σ, A σ → neg' σ → ¬ G σ) (hcons) :
    (P.extend pos' neg' hcons).Sound G := fun σ ha =>
  ⟨fun h => h.elim (hP σ ha).1 (hpos σ ha), fun h => h.elim (hP σ ha).2 (hneg σ ha)⟩

/-- Sound rules are consistent at every admissible valuation where their source holds or fails:
soundness of the result supplies the hypothesis of `extend`. -/
theorem consistent_of_sound {P : EvidenceOn A} {G : Valuation → Prop} (hP : P.Sound G)
    {pos' neg' : Valuation → Prop} (hpos : ∀ σ, A σ → pos' σ → G σ)
    (hneg : ∀ σ, A σ → neg' σ → ¬ G σ) :
    ∀ σ, A σ → (P.neg σ ∨ neg' σ) → (P.pos σ ∨ pos' σ) → False :=
  fun σ ha hn hp =>
    hn.elim (hP σ ha).2 (hneg σ ha) (hp.elim (hP σ ha).1 (hpos σ ha))

/-! ## NEG1.5: what emptiness shows (L11, L12) -/

/-- `empty A` is sound against every source proposition. -/
theorem empty_sound (G : Valuation → Prop) : (empty A).Sound G := fun _ _ =>
  ⟨False.elim, False.elim⟩

/-- L12: emptiness refutes `G` with exactly two premises: `G` implies positive evidence
(positive completeness, at `σ`), and there is no positive evidence at `σ`. -/
theorem refute_of_empty {P : EvidenceOn A} {G : Valuation → Prop} {σ : Valuation}
    (hc : G σ → P.pos σ) (he : ¬ P.pos σ) : ¬ G σ :=
  fun hg => he (hc hg)

/-- L12, with the registered completeness half. -/
theorem PosComplete.refute {P : EvidenceOn A} {G : Valuation → Prop} (hc : P.PosComplete G)
    {σ : Valuation} (ha : A σ) (he : ¬ P.pos σ) : ¬ G σ :=
  refute_of_empty (hc σ ha) he

end EvidenceOn

end KicsLean
