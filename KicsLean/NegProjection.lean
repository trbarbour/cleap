import KicsLean.Negation
theorem CleapLibraryModule.KicsLean.NegProjection.runtime : True := trivial

/-!
# KicsLean.NegProjection: signed answers, the projection theorem (step NEG2)

doc/TASK-NEG2.md (Y6–Y11; H4, H7–H10 in general form); doc/NEGATION.md; doc/DESIGN.md D24,
D41, D43.

An answer has private witnesses: bindings, aliases, choices, a log, a residual condition. To
compare a positive answer with a negative one they are projected to what the two share: the
query's **public interface**. This module states that projection and what it preserves, for
answers given abstractly, as a sign and a predicate on valuations (Y7). It says nothing of how
answers are produced: no statement mentions an order, a cost, a bound or a run (test C4).

* NEG2.3: an interface is a list of public roots, each with its whole subtree of argument holes
  (Y6, step P9's read sets); agreement on it; a source meaning invariant under agreement; the
  answer relation of a sign at a public valuation (Y7): some answer of that sign and some
  admissible extension satisfy it jointly, in one model (D41).
* NEG2.4: the projection theorem (Y8, H4). If every positive answer establishes `G` and every
  negative answer `¬ G`, for one `G` invariant under agreement, the two relations are disjoint
  at every public valuation, whatever private extensions they pick; and they form evidence over
  the public valuations, sound against `G`. Conversely, disjointness of the two relations at
  every public valuation gives such a `G`: the positive relation itself.
* NEG2.5: three binders (Y9). A private witness is existential within one answer (`Rel1`). A
  source existential has negative evidence only when every instance has (`EvidenceOn.ex`). A
  local shared by two conjuncts stays in one model (`Answer.conj`); projecting each conjunct
  apart is weaker (`rel1_conj`).
* NEG2.6: coverage of independently specified evidence (Y10, Y2), with the domain and the rules
  as parameters; a specification defined by the answers being certified makes coverage
  vacuous (`covers_self`, H9).

The examples (H3, H5–H8, H10 and the tests C1–C5) are in `Cleap/Tests/NegProjection.lean`.
-/

namespace KicsLean

namespace NegProjection

/-! ## NEG2.3: interfaces and agreement (Y6) -/

/-- The root path of an ID. The same function as `ID.root` of `KicsLean.Prepare`, which this
module doesn't import (it would bring in the search). -/
def rootOf : ID → Path
  | .prog p => p
  | .arg _ i => rootOf i

@[simp] theorem rootOf_arg (t : Nat) (i : ID) : rootOf (.arg t i) = rootOf i := rfl

/-- A query's public interface (Y6): its public roots. A root counts with its whole subtree of
argument holes (step P9's read sets): coherence fixes a root's children only within its arity,
so agreement on root IDs alone would not fix what a reader of a child sees. -/
structure Interface where
  /-- The public roots. -/
  roots : List Path

namespace Interface

/-- Agreement on the interface: equal at every ID whose root is public. -/
def Agree (X : Interface) (σ τ : Valuation) : Prop := ∀ i, rootOf i ∈ X.roots → σ i = τ i

theorem Agree.refl (X : Interface) (σ : Valuation) : X.Agree σ σ := fun _ _ => rfl

theorem Agree.symm {X : Interface} {σ τ : Valuation} (h : X.Agree σ τ) : X.Agree τ σ :=
  fun i hi => (h i hi).symm

theorem Agree.trans {X : Interface} {σ τ υ : Valuation} (h₁ : X.Agree σ τ) (h₂ : X.Agree τ υ) :
    X.Agree σ υ := fun i hi => (h₁ i hi).trans (h₂ i hi)

/-- The empty interface: nothing is public. Any two valuations agree on it. -/
def none : Interface := ⟨[]⟩

theorem agree_none (σ τ : Valuation) : none.Agree σ τ := fun _ h => nomatch h

/-- A source meaning invariant under agreement on the interface (Y6): it reads only public
subtrees. With `Agree.symm`, one direction is enough. -/
def Invariant (X : Interface) (G : Valuation → Prop) : Prop :=
  ∀ σ τ, X.Agree σ τ → G σ → G τ

theorem Invariant.iff {X : Interface} {G : Valuation → Prop} (h : X.Invariant G)
    {σ τ : Valuation} (ha : X.Agree σ τ) : G σ ↔ G τ := ⟨h σ τ ha, h τ σ ha.symm⟩

/-- Every source meaning is invariant under the empty interface only if it is constant. -/
theorem Invariant.none_const {G : Valuation → Prop} (h : none.Invariant G) (σ τ : Valuation) :
    G σ → G τ := h σ τ (agree_none σ τ)

/-- Membership of a root in a list of roots, decided by structural recursion, with no axiom
(the library instance uses `propext`). -/
def decMem (p : Path) : (l : List Path) → Decidable (p ∈ l)
  | [] => isFalse (fun h => nomatch h)
  | q :: l =>
    if h : p = q then isTrue (h ▸ List.Mem.head _)
    else match decMem p l with
      | isTrue hm => isTrue (.tail _ hm)
      | isFalse hm => isFalse fun h' => by
          cases h' with
          | head => exact h rfl
          | tail _ h'' => exact hm h''

/-- Public on `X`, the rest from `τ`: the valuation that takes each public root's whole subtree
from `σ` and every other ID from `τ`. -/
def glue (X : Interface) (σ τ : Valuation) : Valuation := fun i =>
  match decMem (rootOf i) X.roots with
  | isTrue _ => σ i
  | isFalse _ => τ i

theorem glue_public (X : Interface) (σ τ : Valuation) {i : ID} (hi : rootOf i ∈ X.roots) :
    X.glue σ τ i = σ i := by
  unfold glue
  split
  · rfl
  · contradiction

theorem glue_private (X : Interface) (σ τ : Valuation) {i : ID} (hi : rootOf i ∉ X.roots) :
    X.glue σ τ i = τ i := by
  unfold glue
  split
  · contradiction
  · rfl

theorem agree_glue (X : Interface) (σ τ : Valuation) : X.Agree σ (X.glue σ τ) := fun _ hi =>
  (glue_public X σ τ hi).symm

/-- Coherence at one ID and one hole moves between two valuations equal at both. -/
theorem coherent_at_of_eq {v w : Valuation} {i : ID} {t : Nat} (e₁ : v i = w i)
    (e₂ : v (.arg t i) = w (.arg t i))
    (hw : ∀ h : t < (w i).arity, (w i).args[t] = w (.arg t i)) (h : t < (v i).arity) :
    (v i).args[t] = v (.arg t i) := by
  rw [e₂]; revert h; rw [e₁]; exact hw

/-- Gluing two coherent valuations is coherent: an ID and its argument holes have one root, so
each is taken from the same valuation. -/
theorem glue_coherent (X : Interface) {σ τ : Valuation} (hσ : Coherent σ) (hτ : Coherent τ) :
    Coherent (X.glue σ τ) := fun i t =>
  match decMem (rootOf i) X.roots with
  | isTrue hi =>
    coherent_at_of_eq (glue_public X σ τ hi) (glue_public X σ τ (i := .arg t i) hi) (hσ i t)
  | isFalse hi =>
    coherent_at_of_eq (glue_private X σ τ hi) (glue_private X σ τ (i := .arg t i) hi) (hτ i t)

/-- Gluing two admissible valuations is admissible (D39): well-typedness is checked ID by ID. -/
theorem glue_admissible (X : Interface) {Γ : TypingCtx} {σ τ : Valuation}
    (hσ : Admissible Γ σ) (hτ : Admissible Γ τ) : Admissible Γ (X.glue σ τ) :=
  ⟨glue_coherent X hσ.1 hτ.1, fun i s h =>
    match decMem (rootOf i) X.roots with
    | isTrue hi => by rw [glue_public X σ τ hi]; exact hσ.2 i s h
    | isFalse hi => by rw [glue_private X σ τ hi]; exact hτ.2 i s h⟩

end Interface

open Interface

/-! ## NEG2.3: answers and the answer relation (Y7) -/

/-- A sign applied to a proposition: the proposition for `true`, its refutation for `false`. -/
def Signed : Bool → Prop → Prop
  | true, p => p
  | false, p => ¬ p

/-- An answer, abstractly (Y7): its sign, and what one joint model must satisfy: its bindings,
aliases, choices, log, residual condition and result observations, all at one valuation (D41).
Private witnesses are whatever the predicate reads outside the interface. -/
structure Answer where
  /-- `true` for an answer to the positive request, `false` for the negative. -/
  sign : Bool
  /-- Joint satisfaction at one valuation. -/
  sat : Valuation → Prop

/-- One answer projected to the interface (Y7, Y9's private witness): some valuation of the
domain that agrees with `ρ` on the interface satisfies the answer. The extension is chosen per
answer and per public valuation. -/
def Rel1 (A : Valuation → Prop) (X : Interface) (a : Answer) (ρ : Valuation) : Prop :=
  ∃ σ, A σ ∧ X.Agree ρ σ ∧ a.sat σ

/-- The answer relation (Y7): sign `s` holds at the public valuation `ρ` when some answer of
sign `s` in the set holds there projected. -/
def Rel (A : Valuation → Prop) (X : Interface) (ans : Answer → Prop) (s : Bool)
    (ρ : Valuation) : Prop :=
  ∃ a, ans a ∧ a.sign = s ∧ Rel1 A X a ρ

/-- The public valuations: those with an extension in the domain. -/
def Public (A : Valuation → Prop) (X : Interface) (ρ : Valuation) : Prop :=
  ∃ σ, A σ ∧ X.Agree ρ σ

theorem public_of_mem {A : Valuation → Prop} (X : Interface) {σ : Valuation} (h : A σ) :
    Public A X σ := ⟨σ, h, Agree.refl X σ⟩

/-- The projected relation reads only the interface. -/
theorem rel1_invariant {A : Valuation → Prop} {X : Interface} (a : Answer) :
    X.Invariant (Rel1 A X a) := fun _ _ hag ⟨σ, ha, hρ, hs⟩ =>
  ⟨σ, ha, hag.symm.trans hρ, hs⟩

theorem rel_invariant {A : Valuation → Prop} {X : Interface} (ans : Answer → Prop) (s : Bool) :
    X.Invariant (Rel A X ans s) := fun _ _ hag ⟨a, hm, hs, h⟩ =>
  ⟨a, hm, hs, rel1_invariant a _ _ hag h⟩

/-- An answer satisfied at a valuation of the domain holds projected there. -/
theorem rel1_of_sat {A : Valuation → Prop} (X : Interface) {a : Answer} {σ : Valuation}
    (ha : A σ) (hs : a.sat σ) : Rel1 A X a σ := ⟨σ, ha, Agree.refl X σ, hs⟩

/-! ## NEG2.4: the projection theorem (Y8, H4) -/

/-- Every answer establishes its sign of `G` at every valuation of the domain that satisfies it:
soundness of the answers, at full valuations. -/
def AnswersSound (A : Valuation → Prop) (ans : Answer → Prop) (G : Valuation → Prop) : Prop :=
  ∀ a, ans a → ∀ σ, A σ → a.sat σ → Signed a.sign (G σ)

/-- Soundness of the answer relation at public valuations: the positive relation establishes
`G ρ`, the negative `¬ G ρ`, at every `ρ`. -/
def RelSound (A : Valuation → Prop) (X : Interface) (ans : Answer → Prop)
    (G : Valuation → Prop) : Prop :=
  ∀ ρ, (Rel A X ans true ρ → G ρ) ∧ (Rel A X ans false ρ → ¬ G ρ)

/-- Soundness at full valuations against an invariant `G` is soundness at public valuations:
the private extension of each answer is moved back to `ρ` by invariance. -/
theorem relSound_of_sound {A : Valuation → Prop} {X : Interface} {ans : Answer → Prop}
    {G : Valuation → Prop} (hinv : X.Invariant G) (hs : AnswersSound A ans G) :
    RelSound A X ans G := fun ρ =>
  ⟨fun ⟨a, hm, hsg, σ, ha, hρ, hsat⟩ => by
      have h := hs a hm σ ha hsat
      rw [hsg] at h
      exact hinv σ ρ hρ.symm h,
   fun ⟨a, hm, hsg, σ, ha, hρ, hsat⟩ hg => by
      have h := hs a hm σ ha hsat
      rw [hsg] at h
      exact h (hinv ρ σ hρ hg)⟩

/-- **H4, the projection theorem (Y8).** With every positive answer establishing `G` and every
negative answer `¬ G`, for one source meaning `G` invariant under agreement on the interface,
no public valuation has both a positive and a negative answer, even when their private
extensions differ. Disjointness is derived, not assumed, and holds at every `ρ`. -/
theorem projection {A : Valuation → Prop} {X : Interface} {ans : Answer → Prop}
    {G : Valuation → Prop} (hinv : X.Invariant G) (hs : AnswersSound A ans G) (ρ : Valuation) :
    ¬ (Rel A X ans true ρ ∧ Rel A X ans false ρ) := fun ⟨hp, hn⟩ =>
  ((relSound_of_sound hinv hs ρ).2 hn) ((relSound_of_sound hinv hs ρ).1 hp)

/-- H4 as evidence: the two relations are evidence over the public valuations, whose
disjointness is the projection theorem. NEG1's algebra applies to it. -/
def project (A : Valuation → Prop) (X : Interface) (ans : Answer → Prop) (G : Valuation → Prop)
    (hinv : X.Invariant G) (hs : AnswersSound A ans G) : EvidenceOn (Public A X) where
  pos := Rel A X ans true
  neg := Rel A X ans false
  disj ρ _ hn hp := projection hinv hs ρ ⟨hp, hn⟩

/-- H4: the projected evidence is sound against `G`. -/
theorem project_sound {A : Valuation → Prop} {X : Interface} {ans : Answer → Prop}
    {G : Valuation → Prop} (hinv : X.Invariant G) (hs : AnswersSound A ans G) :
    (project A X ans G hinv hs).Sound G := fun ρ _ => relSound_of_sound hinv hs ρ

/-- The converse of Y8: if the two relations are disjoint at every public valuation, the
positive relation is an invariant source meaning against which every answer is sound. So
"disjoint after projection" and "sound against one invariant source" are the same condition;
without the second, disjointness at full valuations doesn't give the first (the hidden bit,
H5). -/
theorem projection_converse {A : Valuation → Prop} {X : Interface} {ans : Answer → Prop}
    (hd : ∀ ρ, ¬ (Rel A X ans true ρ ∧ Rel A X ans false ρ)) :
    X.Invariant (Rel A X ans true) ∧ AnswersSound A ans (Rel A X ans true) :=
  ⟨rel_invariant ans true, fun a hm σ ha hs => by
    cases hsg : a.sign with
    | true => exact ⟨a, hm, hsg, rel1_of_sat X ha hs⟩
    | false => exact fun hp => hd σ ⟨hp, a, hm, hsg, rel1_of_sat X ha hs⟩⟩

/-- Y8 with its converse: an invariant source with both signs sound exists exactly when the two
relations are disjoint at every public valuation. -/
theorem projection_iff {A : Valuation → Prop} {X : Interface} {ans : Answer → Prop} :
    (∃ G, X.Invariant G ∧ AnswersSound A ans G) ↔
      ∀ ρ, ¬ (Rel A X ans true ρ ∧ Rel A X ans false ρ) :=
  ⟨fun ⟨_, hinv, hs⟩ => projection hinv hs,
   fun hd => ⟨_, (projection_converse hd).1, (projection_converse hd).2⟩⟩

/-- Y2: soundness of answers survives restriction of the domain: old successes survive on the
worlds that remain. -/
theorem AnswersSound.restrict {A A' : Valuation → Prop} (h : ∀ σ, A' σ → A σ)
    {ans : Answer → Prop} {G : Valuation → Prop} (hs : AnswersSound A ans G) :
    AnswersSound A' ans G := fun a hm σ ha => hs a hm σ (h σ ha)

/-! ## NEG2.5: three binders (Y9) -/

/-- A local shared by two conjuncts (Y9): one answer whose joint model satisfies both, so the
local stays in scope across the conjunction (D24, D41). -/
def Answer.conj (a b : Answer) : Answer where
  sign := true
  sat σ := a.sat σ ∧ b.sat σ

/-- The shared local, projected, gives each conjunct projected; the converse fails when a
private local is hidden in each conjunct apart (H7, in the tests). -/
theorem rel1_conj {A : Valuation → Prop} {X : Interface} {a b : Answer} {ρ : Valuation}
    (h : Rel1 A X (a.conj b) ρ) : Rel1 A X a ρ ∧ Rel1 A X b ρ :=
  h.elim fun σ ⟨ha, hρ, hsa, hsb⟩ => ⟨⟨σ, ha, hρ, hsa⟩, ⟨σ, ha, hρ, hsb⟩⟩

end NegProjection

namespace EvidenceOn

variable {A : Valuation → Prop}

/-- A source existential (Y9): positive evidence for some instance, negative evidence for
every instance (`doc/NEGATION.md`, strong duals). -/
def ex {ι : Type} (P : ι → EvidenceOn A) : EvidenceOn A where
  pos σ := ∃ i, (P i).pos σ
  neg σ := ∀ i, (P i).neg σ
  disj σ ha hn hp := hp.elim fun i h => (P i).disj σ ha (hn i) h

/-- A source universal: the dual. Its negative evidence is a counterexample. -/
def all {ι : Type} (P : ι → EvidenceOn A) : EvidenceOn A where
  pos σ := ∀ i, (P i).pos σ
  neg σ := ∃ i, (P i).neg σ
  disj σ ha hn hp := hn.elim fun i h => (P i).disj σ ha h (hp i)

/-- The dual of a source existential, by definition. -/
theorem not_ex {ι : Type} (P : ι → EvidenceOn A) : ~(ex P) = all (fun i => ~(P i)) := rfl

/-- H8: negative evidence for a source existential is negative evidence for every instance. -/
theorem ex_neg_iff {ι : Type} (P : ι → EvidenceOn A) (σ : Valuation) :
    (ex P).neg σ ↔ ∀ i, (P i).neg σ := Iff.rfl

/-- Soundness is preserved by a source existential, against `∃ i, G i`. -/
theorem Sound.ex {ι : Type} {P : ι → EvidenceOn A} {G : ι → Valuation → Prop}
    (h : ∀ i, (P i).Sound (G i)) : (ex P).Sound (fun σ => ∃ i, G i σ) := fun σ ha =>
  ⟨fun ⟨i, hp⟩ => ⟨i, ((h i) σ ha).1 hp⟩, fun hn ⟨i, hg⟩ => ((h i) σ ha).2 (hn i) hg⟩

/-- The negative half for a source existential needs no decision: `¬ ∃` is `∀ ¬`. -/
theorem NegComplete.ex {ι : Type} {P : ι → EvidenceOn A} {G : ι → Valuation → Prop}
    (h : ∀ i, (P i).NegComplete (G i)) : (ex P).NegComplete (fun σ => ∃ i, G i σ) :=
  fun σ ha hg i => h i σ ha (fun hi => hg ⟨i, hi⟩)

end EvidenceOn

namespace NegProjection

/-! ## NEG2.6: coverage against a specification (Y10, Y2) -/

/-- Coverage (Y10): the answer relation covers specified evidence `E` over the domain `B`, the
assumptions. Positive evidence implies the positive relation and negative evidence the
negative one. The domain and the rule set (through `E`) are parameters of the claim (Y2). This
step states coverage; it proves it for no search. -/
def Covers {B : Valuation → Prop} (E : EvidenceOn B) (R : Bool → Valuation → Prop) : Prop :=
  ∀ ρ, B ρ → (E.pos ρ → R true ρ) ∧ (E.neg ρ → R false ρ)

/-- **H9 (Y10).** A specification defined as the successes of the answers being certified is
covered by them, whatever they are: such a coverage claim says nothing. -/
theorem covers_self {B : Valuation → Prop} (E : EvidenceOn B) (R : Bool → Valuation → Prop)
    (hp : ∀ ρ, E.pos ρ → R true ρ) (hn : ∀ ρ, E.neg ρ → R false ρ) : Covers E R :=
  fun ρ _ => ⟨hp ρ, hn ρ⟩

/-- H9 for projected answers: the projection of any answer set, sound against an invariant
source, covers itself as a specification. -/
theorem project_covers_self {A : Valuation → Prop} {X : Interface} {ans : Answer → Prop}
    {G : Valuation → Prop} (hinv : X.Invariant G) (hs : AnswersSound A ans G) :
    Covers (project A X ans G hinv hs) (Rel A X ans) :=
  covers_self _ _ (fun _ => id) (fun _ => id)

/-- Coverage of more evidence gives coverage of less: what growth of the rules can break. -/
theorem Covers.mono {B : Valuation → Prop} {E E' : EvidenceOn B} {R : Bool → Valuation → Prop}
    (h : Covers E R) (hp : ∀ ρ, B ρ → E'.pos ρ → E.pos ρ) (hn : ∀ ρ, B ρ → E'.neg ρ → E.neg ρ) :
    Covers E' R := fun ρ hb =>
  ⟨fun h' => (h ρ hb).1 (hp ρ hb h'), fun h' => (h ρ hb).2 (hn ρ hb h')⟩

end NegProjection

end KicsLean
