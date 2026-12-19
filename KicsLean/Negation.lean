import KicsLean.SortedModel

/-!
# KicsLean.Negation: evidence for two polarities, and its laws (step NEG1)

doc/TASK-NEG1.md (W1–W11, L1–L12); doc/NEGATION.md; doc/DESIGN.md D39, D41, D43, L15.

A relation answers two requests: one for positive evidence and one for negative evidence.
Here evidence is a **proposition on valuations**, one per polarity, over a typing context
(W1). The two exclude each other at every admissible valuation: coherent, and well-typed in
the context (D39). Either may be absent, and both may be: the goal is then *undetermined*
(W3), which is a fact about the evidence, not a third value.

This module fixes the vocabulary of D43 and nothing of how evidence is produced: no statement
mentions an order, a cost, a multiplicity or a bound (W4, test C4 of the brief).

* `Evidence Γ`, the three operations `and`, `or`, `not` (W2) and their disjointness (L1).
* Involution and both dualities, as equalities of evidence (L2); undetermined goals (L3).
* Soundness against a source proposition, preserved by the operations (W5, L4); exactness and
  the two halves of logical completeness, registered apart (W7, W8); what each half becomes
  under strong negation (W11, L5); splitting a refuted conjunction (W10, L6); why the positive
  meaning of `~P` is `P`'s negative evidence and not any refutation (W6, L7).
* Growth of an open predicate (W9); emptiness (L11, L12).

The examples (Fred, Tweety, `Even`, the scope pair and the coin) are in
`Cleap/Tests/Negation.lean`.
-/

namespace KicsLean

/-! ## NEG1.1: evidence pairs over a typing context (W1, W2, L1) -/

/-- The valuations at which evidence is compared (D39): coherent, and well-typed in `Γ`. -/
def Admissible (Γ : TypingCtx) (σ : Valuation) : Prop :=
  Coherent σ ∧ WellTypedValuation Γ σ

/-- Evidence for a goal over the typing context `Γ` (W1): a positive and a negative
proposition on valuations, which no admissible valuation satisfies together. Nothing here says
how either is established. -/
structure Evidence (Γ : TypingCtx) where
  /-- Positive evidence at a valuation. -/
  pos : Valuation → Prop
  /-- Negative evidence at a valuation. -/
  neg : Valuation → Prop
  /-- The two exclude each other at every admissible valuation (D43). -/
  disj : ∀ σ, Admissible Γ σ → neg σ → pos σ → False

namespace Evidence

variable {Γ : TypingCtx}

/-- Conjunction (W2): both positive, or either negative. -/
def and (P Q : Evidence Γ) : Evidence Γ where
  pos σ := P.pos σ ∧ Q.pos σ
  neg σ := P.neg σ ∨ Q.neg σ
  disj σ ha hn hp := hn.elim (fun h => P.disj σ ha h hp.1) (fun h => Q.disj σ ha h hp.2)

/-- Disjunction (W2): either positive, or both negative. It is logical: a shared
nondeterministic choice has its own scope and identity and is not this operation. -/
def or (P Q : Evidence Γ) : Evidence Γ where
  pos σ := P.pos σ ∨ Q.pos σ
  neg σ := P.neg σ ∧ Q.neg σ
  disj σ ha hn hp := hp.elim (fun h => P.disj σ ha hn.1 h) (fun h => Q.disj σ ha hn.2 h)

/-- Strong negation (W2): the two requests swapped. -/
def not (P : Evidence Γ) : Evidence Γ where
  pos := P.neg
  neg := P.pos
  disj σ ha hn hp := P.disj σ ha hp hn

@[inherit_doc] prefix:max "~" => Evidence.not

/-- No evidence of either polarity at any valuation. -/
def empty (Γ : TypingCtx) : Evidence Γ where
  pos _ := False
  neg _ := False
  disj _ _ h _ := h

/-- L1: each operation's result is disjoint at every admissible valuation. The field `disj`
of the three definitions above is the proof; these restate it for each. -/
theorem and_disjoint (P Q : Evidence Γ) {σ : Valuation} (ha : Admissible Γ σ) :
    ¬ ((P.and Q).neg σ ∧ (P.and Q).pos σ) := fun h => (P.and Q).disj σ ha h.1 h.2

theorem or_disjoint (P Q : Evidence Γ) {σ : Valuation} (ha : Admissible Γ σ) :
    ¬ ((P.or Q).neg σ ∧ (P.or Q).pos σ) := fun h => (P.or Q).disj σ ha h.1 h.2

theorem not_disjoint (P : Evidence Γ) {σ : Valuation} (ha : Admissible Γ σ) :
    ¬ ((~P).neg σ ∧ (~P).pos σ) := fun h => (~P).disj σ ha h.1 h.2

/-! ## NEG1.2: the laws (W4, L2, L3) -/

/-- L2: strong negation is an involution, as an equality of evidence. -/
theorem not_not (P : Evidence Γ) : ~(~P) = P := rfl

/-- L2: the dual of a conjunction. -/
theorem not_and (P Q : Evidence Γ) : ~(P.and Q) = (~P).or (~Q) := rfl

/-- L2: the dual of a disjunction. -/
theorem not_or (P Q : Evidence Γ) : ~(P.or Q) = (~P).and (~Q) := rfl

/-- Undetermined at `σ` (W3): neither polarity has evidence. -/
def Undet (P : Evidence Γ) (σ : Valuation) : Prop := ¬ P.pos σ ∧ ¬ P.neg σ

/-- L3: an undetermined goal leaves its excluded middle undetermined. -/
theorem undet_em {P : Evidence Γ} {σ : Valuation} (h : P.Undet σ) : (P.or (~P)).Undet σ :=
  ⟨fun hp => hp.elim h.1 h.2, fun hn => h.2 hn.1⟩

/-- L3: an undetermined goal leaves its contradiction undetermined. -/
theorem undet_contra {P : Evidence Γ} {σ : Valuation} (h : P.Undet σ) :
    (P.and (~P)).Undet σ :=
  ⟨fun hp => h.1 hp.1, fun hn => hn.elim h.2 h.1⟩

/-- L3: the positive side of a contradiction holds at no admissible valuation. Lean refutes
it; that refutation is not negative evidence (`undet_contra`). -/
theorem contra_pos_false (P : Evidence Γ) {σ : Valuation} (ha : Admissible Γ σ) :
    ¬ (P.and (~P)).pos σ := fun h => P.disj σ ha h.2 h.1

/-! ## NEG1.3: soundness, exactness, completeness (W5–W8, W10, W11; L4–L7) -/

/-- Soundness against a source proposition (W5, L15), stated without any account of how the
evidence is produced: positive evidence implies `G`, negative evidence implies `¬ G`, at every
admissible valuation. -/
def Sound (P : Evidence Γ) (G : Valuation → Prop) : Prop :=
  ∀ σ, Admissible Γ σ → (P.pos σ → G σ) ∧ (P.neg σ → ¬ G σ)

/-- L4: soundness is preserved by conjunction. -/
theorem Sound.and {P Q : Evidence Γ} {G H : Valuation → Prop} (hP : P.Sound G)
    (hQ : Q.Sound H) : (P.and Q).Sound (fun σ => G σ ∧ H σ) := fun σ ha =>
  ⟨fun hp => ⟨(hP σ ha).1 hp.1, (hQ σ ha).1 hp.2⟩,
   fun hn hg => hn.elim (fun h => (hP σ ha).2 h hg.1) (fun h => (hQ σ ha).2 h hg.2)⟩

/-- L4: soundness is preserved by disjunction. -/
theorem Sound.or {P Q : Evidence Γ} {G H : Valuation → Prop} (hP : P.Sound G)
    (hQ : Q.Sound H) : (P.or Q).Sound (fun σ => G σ ∨ H σ) := fun σ ha =>
  ⟨fun hp => hp.elim (fun h => .inl ((hP σ ha).1 h)) (fun h => .inr ((hQ σ ha).1 h)),
   fun hn hg => hg.elim ((hP σ ha).2 hn.1) ((hQ σ ha).2 hn.2)⟩

/-- L4: soundness is preserved by strong negation, against `¬ G`. -/
theorem Sound.not {P : Evidence Γ} {G : Valuation → Prop} (hP : P.Sound G) :
    (~P).Sound (fun σ => ¬ G σ) := fun σ ha =>
  ⟨(hP σ ha).2, fun hn hg => hg ((hP σ ha).1 hn)⟩

/-- An exact positive reading (W8): positive evidence is `G`. -/
def Exact (P : Evidence Γ) (G : Valuation → Prop) : Prop :=
  ∀ σ, Admissible Γ σ → (P.pos σ ↔ G σ)

/-- Logical completeness, positive half (W7): `G` implies positive evidence. Registered only
when proved, and apart from the negative half. -/
def PosComplete (P : Evidence Γ) (G : Valuation → Prop) : Prop :=
  ∀ σ, Admissible Γ σ → G σ → P.pos σ

/-- Logical completeness, negative half (W7): `¬ G` implies negative evidence. -/
def NegComplete (P : Evidence Γ) (G : Valuation → Prop) : Prop :=
  ∀ σ, Admissible Γ σ → ¬ G σ → P.neg σ

/-- Exactness is the positive half of soundness together with positive completeness. -/
theorem exact_iff {P : Evidence Γ} {G : Valuation → Prop} :
    P.Exact G ↔ (∀ σ, Admissible Γ σ → P.pos σ → G σ) ∧ P.PosComplete G :=
  ⟨fun h => ⟨fun σ ha => (h σ ha).1, fun σ ha => (h σ ha).2⟩,
   fun h σ ha => ⟨h.1 σ ha, h.2 σ ha⟩⟩

/-- L5: exactness is preserved by conjunction. -/
theorem Exact.and {P Q : Evidence Γ} {G H : Valuation → Prop} (hP : P.Exact G)
    (hQ : Q.Exact H) : (P.and Q).Exact (fun σ => G σ ∧ H σ) := fun σ ha =>
  and_congr (hP σ ha) (hQ σ ha)

/-- L5: exactness is preserved by disjunction. -/
theorem Exact.or {P Q : Evidence Γ} {G H : Valuation → Prop} (hP : P.Exact G)
    (hQ : Q.Exact H) : (P.or Q).Exact (fun σ => G σ ∨ H σ) := fun σ ha =>
  or_congr (hP σ ha) (hQ σ ha)

/-- L5: under strong negation, exactness of `P` gives exactly this: `~P`'s negative evidence
is `G`. -/
theorem Exact.not_neg {P : Evidence Γ} {G : Valuation → Prop} (hP : P.Exact G) :
    ∀ σ, Admissible Γ σ → ((~P).neg σ ↔ G σ) := hP

/-- L5 (W11): the positive completeness of `~P` against `¬ G` is the negative completeness of
`P` against `G`. -/
theorem posComplete_not_iff {P : Evidence Γ} {G : Valuation → Prop} :
    (~P).PosComplete (fun σ => ¬ G σ) ↔ P.NegComplete G := Iff.rfl

/-- L5 (W11): the negative completeness of `~P` against `¬ G` is `¬¬ G → P.pos`. -/
theorem negComplete_not_iff {P : Evidence Γ} {G : Valuation → Prop} :
    (~P).NegComplete (fun σ => ¬ G σ) ↔ ∀ σ, Admissible Γ σ → ¬¬ G σ → P.pos σ := Iff.rfl

/-- `G` is stable at every admissible valuation: double negation can be removed there. -/
def Stable (Γ : TypingCtx) (G : Valuation → Prop) : Prop :=
  ∀ σ, Admissible Γ σ → ¬¬ G σ → G σ

/-- A decidable proposition is stable, with no axiom. -/
theorem stable_of_decidable {G : Valuation → Prop} [∀ σ, Decidable (G σ)] : Stable Γ G :=
  fun σ _ h => if hg : G σ then hg else absurd hg h

/-- L5 (W11): with stability of `G` as an explicit hypothesis, positive completeness of `P`
gives the negative completeness of `~P` against `¬ G`. No classical axiom supplies it. -/
theorem PosComplete.not_neg {P : Evidence Γ} {G : Valuation → Prop} (hP : P.PosComplete G)
    (hs : Stable Γ G) : (~P).NegComplete (fun σ => ¬ G σ) := fun σ ha h =>
  hP σ ha (hs σ ha h)

/-- L5, the decidable case. -/
theorem PosComplete.not_neg_of_decidable {P : Evidence Γ} {G : Valuation → Prop}
    [∀ σ, Decidable (G σ)] (hP : P.PosComplete G) : (~P).NegComplete (fun σ => ¬ G σ) :=
  hP.not_neg stable_of_decidable

/-- Exact positive evidence and no negative evidence: `pos := G`. The instance of L5 that shows
stability is needed. -/
def ofPos (Γ : TypingCtx) (G : Valuation → Prop) : Evidence Γ where
  pos := G
  neg _ := False
  disj _ _ h _ := h

theorem ofPos_exact (G : Valuation → Prop) : (ofPos Γ G).Exact G := fun _ _ => Iff.rfl

/-- L5: for `ofPos Γ G`, the negative completeness of the negation against `¬ G` is exactly
stability of `G`. So it holds for every `G` only if double negation can be removed from every
such proposition: the hypothesis of `PosComplete.not_neg` can't be dropped without a classical
principle. -/
theorem ofPos_not_negComplete_iff (G : Valuation → Prop) :
    (~(ofPos Γ G)).NegComplete (fun σ => ¬ G σ) ↔ Stable Γ G := Iff.rfl

/-- L6 (W10): the split of a refuted conjunction at one admissible valuation. It needs a
decision of `G` there **and** the negative completeness of both operands; from these, a
refutation of `G ∧ H` gives negative evidence for the conjunction. -/
theorem neg_and_of_refuted {P Q : Evidence Γ} {G H : Valuation → Prop} {σ : Valuation}
    (ha : Admissible Γ σ) (hdec : G σ ∨ ¬ G σ) (hP : P.NegComplete G) (hQ : Q.NegComplete H)
    (h : ¬ (G σ ∧ H σ)) : (P.and Q).neg σ :=
  hdec.elim (fun hg => .inr (hQ σ ha (fun hh => h ⟨hg, hh⟩))) (fun hg => .inl (hP σ ha hg))

/-- W10: a certified joint refutation of a conjunction, kept as a proof of `¬ (G ∧ H)` at every
admissible valuation. It is not negative evidence, and the strong dual is not changed to accept
it (`refutation_not_neg` in the tests). -/
def JointRefutation (Γ : TypingCtx) (G H : Valuation → Prop) : Prop :=
  ∀ σ, Admissible Γ σ → ¬ (G σ ∧ H σ)

/-- L7 (W6): the rejected reading of a strong negation, where its positive meaning is any
refutation of the source proposition. Its disjointness needs `P` sound. -/
def weakNot (P : Evidence Γ) (G : Valuation → Prop) (hP : P.Sound G) : Evidence Γ where
  pos σ := ¬ G σ
  neg := P.pos
  disj σ ha hn hp := hp ((hP σ ha).1 hn)

/-- The rejected reading is sound against `¬ G`, so soundness alone doesn't exclude it. -/
theorem weakNot_sound (P : Evidence Γ) (G : Valuation → Prop) (hP : P.Sound G) :
    (weakNot P G hP).Sound (fun σ => ¬ G σ) := fun σ ha =>
  ⟨id, fun hn hg => hg ((hP σ ha).1 hn)⟩

/-- L7: under the rejected reading, the swap of requests fails at an admissible valuation where
`G` is false and `P` has no negative evidence (an open predicate whose refutation no rule
produces): the negation has positive evidence, `P` no negative evidence. -/
theorem weakNot_swap_fails (P : Evidence Γ) (G : Valuation → Prop) (hP : P.Sound G)
    {σ : Valuation} (hg : ¬ G σ) (hn : ¬ P.neg σ) :
    (weakNot P G hP).pos σ ∧ ¬ P.neg σ := ⟨hg, hn⟩

/-- L7: and involution fails where `G` holds and `P` has no positive evidence: negating twice
gives positive evidence that `P` lacks. -/
theorem weakNot_involution_fails (P : Evidence Γ) (G : Valuation → Prop) (hP : P.Sound G)
    {σ : Valuation} (hg : G σ) (hp : ¬ P.pos σ) :
    (weakNot (weakNot P G hP) (fun σ => ¬ G σ) (weakNot_sound P G hP)).pos σ ∧ ¬ P.pos σ :=
  ⟨fun h => h hg, hp⟩

/-! ## Completeness of compounds (W7, W10, W11) -/

/-- The positive half for a conjunction, from both operands'. -/
theorem PosComplete.and {P Q : Evidence Γ} {G H : Valuation → Prop} (hP : P.PosComplete G)
    (hQ : Q.PosComplete H) : (P.and Q).PosComplete (fun σ => G σ ∧ H σ) := fun σ ha h =>
  ⟨hP σ ha h.1, hQ σ ha h.2⟩

/-- The positive half for a disjunction, from both operands'. -/
theorem PosComplete.or {P Q : Evidence Γ} {G H : Valuation → Prop} (hP : P.PosComplete G)
    (hQ : Q.PosComplete H) : (P.or Q).PosComplete (fun σ => G σ ∨ H σ) := fun σ ha h =>
  h.elim (fun h => .inl (hP σ ha h)) (fun h => .inr (hQ σ ha h))

/-- The negative half for a disjunction, from both operands': `¬ (G ∨ H)` gives both
refutations with no decision. -/
theorem NegComplete.or {P Q : Evidence Γ} {G H : Valuation → Prop} (hP : P.NegComplete G)
    (hQ : Q.NegComplete H) : (P.or Q).NegComplete (fun σ => G σ ∨ H σ) := fun σ ha h =>
  ⟨hP σ ha (fun hg => h (.inl hg)), hQ σ ha (fun hh => h (.inr hh))⟩

/-- The negative half for a conjunction needs, beside both operands' halves, a decision of the
first source at each admissible valuation (W10; `neg_and_of_refuted`). -/
theorem NegComplete.and {P Q : Evidence Γ} {G H : Valuation → Prop}
    (hdec : ∀ σ, Admissible Γ σ → G σ ∨ ¬ G σ) (hP : P.NegComplete G)
    (hQ : Q.NegComplete H) : (P.and Q).NegComplete (fun σ => G σ ∧ H σ) := fun σ ha h =>
  neg_and_of_refuted ha (hdec σ ha) hP hQ h

/-! ## Changing the context -/

/-- Evidence over `Γ` is evidence over any `Γ'` whose admissible valuations are admissible for
`Γ`: only the admissible set enters the definition. -/
def restrict {Γ' : TypingCtx} (h : ∀ σ, Admissible Γ' σ → Admissible Γ σ) (P : Evidence Γ) :
    Evidence Γ' where
  pos := P.pos
  neg := P.neg
  disj σ ha := P.disj σ (h σ ha)

/-- The three operations commute with a change of context. -/
theorem restrict_and {Γ' : TypingCtx} (h : ∀ σ, Admissible Γ' σ → Admissible Γ σ)
    (P Q : Evidence Γ) : (P.and Q).restrict h = (P.restrict h).and (Q.restrict h) := rfl

theorem restrict_or {Γ' : TypingCtx} (h : ∀ σ, Admissible Γ' σ → Admissible Γ σ)
    (P Q : Evidence Γ) : (P.or Q).restrict h = (P.restrict h).or (Q.restrict h) := rfl

theorem restrict_not {Γ' : TypingCtx} (h : ∀ σ, Admissible Γ' σ → Admissible Γ σ)
    (P : Evidence Γ) : (~P).restrict h = ~(P.restrict h) := rfl

/-- Soundness survives a change of context. -/
theorem Sound.restrict {Γ' : TypingCtx} (h : ∀ σ, Admissible Γ' σ → Admissible Γ σ)
    {P : Evidence Γ} {G : Valuation → Prop} (hP : P.Sound G) : (P.restrict h).Sound G :=
  fun σ ha => hP σ (h σ ha)

/-! ## Growth of an open predicate (W9) -/

/-- Add rules to evidence: more positive and more negative evidence. Disjointness after the
addition is a hypothesis (`hcons`): the assumptions must stay consistent. -/
def extend (P : Evidence Γ) (pos' neg' : Valuation → Prop)
    (hcons : ∀ σ, Admissible Γ σ → (P.neg σ ∨ neg' σ) → (P.pos σ ∨ pos' σ) → False) :
    Evidence Γ where
  pos σ := P.pos σ ∨ pos' σ
  neg σ := P.neg σ ∨ neg' σ
  disj := hcons

/-- W9: every earlier piece of evidence is kept, positive and negative. -/
theorem extend_keeps (P : Evidence Γ) (pos' neg' : Valuation → Prop) (hcons) (σ : Valuation) :
    (P.pos σ → (P.extend pos' neg' hcons).pos σ) ∧
      (P.neg σ → (P.extend pos' neg' hcons).neg σ) :=
  ⟨.inl, .inl⟩

/-- W9: the extension is sound when `P` and the added rules are. -/
theorem Sound.extend {P : Evidence Γ} {G : Valuation → Prop} (hP : P.Sound G)
    {pos' neg' : Valuation → Prop} (hpos : ∀ σ, Admissible Γ σ → pos' σ → G σ)
    (hneg : ∀ σ, Admissible Γ σ → neg' σ → ¬ G σ) (hcons) :
    (P.extend pos' neg' hcons).Sound G := fun σ ha =>
  ⟨fun h => h.elim (hP σ ha).1 (hpos σ ha), fun h => h.elim (hP σ ha).2 (hneg σ ha)⟩

/-- Sound rules are consistent at every admissible valuation where their source holds or fails:
soundness of the result supplies the hypothesis of `extend`. -/
theorem consistent_of_sound {P : Evidence Γ} {G : Valuation → Prop} (hP : P.Sound G)
    {pos' neg' : Valuation → Prop} (hpos : ∀ σ, Admissible Γ σ → pos' σ → G σ)
    (hneg : ∀ σ, Admissible Γ σ → neg' σ → ¬ G σ) :
    ∀ σ, Admissible Γ σ → (P.neg σ ∨ neg' σ) → (P.pos σ ∨ pos' σ) → False :=
  fun σ ha hn hp =>
    hn.elim (hP σ ha).2 (hneg σ ha) (hp.elim (hP σ ha).1 (hpos σ ha))

/-! ## NEG1.5: what emptiness shows (L11, L12) -/

/-- `empty Γ` is sound against every source proposition. -/
theorem empty_sound (G : Valuation → Prop) : (empty Γ).Sound G := fun _ _ =>
  ⟨False.elim, False.elim⟩

/-- L12: emptiness refutes `G` with exactly two premises: `G` implies positive evidence
(positive completeness, at `σ`), and there is no positive evidence at `σ`. -/
theorem refute_of_empty {P : Evidence Γ} {G : Valuation → Prop} {σ : Valuation}
    (hc : G σ → P.pos σ) (he : ¬ P.pos σ) : ¬ G σ :=
  fun hg => he (hc hg)

/-- L12, with the registered completeness half. -/
theorem PosComplete.refute {P : Evidence Γ} {G : Valuation → Prop} (hc : P.PosComplete G)
    {σ : Valuation} (ha : Admissible Γ σ) (he : ¬ P.pos σ) : ¬ G σ :=
  refute_of_empty (hc σ ha) he

end Evidence

end KicsLean
