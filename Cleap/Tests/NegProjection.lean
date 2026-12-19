import KicsLean.NegProjection
import Cleap.Tests.Negation

/-!
# Cleap.Tests.NegProjection: signed answers and the projection theorem (step NEG2)

doc/TASK-NEG2.md: the instances H3, H5–H8 and H10, and the tests C1–C5, over
`KicsLean/Negation.lean` and `KicsLean/NegProjection.lean`.

* H3: the split by a weak excluded middle, with no decision of either side.
* H5: the hidden bit. H6: `x = 3` with `x` public. H7: the shared local. H8: a source
  existential. Y9's private witness. H9, H10: coverage.
* C1: axioms pinned. C2: an empty domain. C3: a registry keyed by the normalised program.
  C4: no statement about fuel, search, probes or solvers. C5: NEG1's theorems in their old
  statements, each proved by the new one.
-/

namespace Cleap.Tests.NegProjection

open KicsLean KicsLean.EvidenceOn KicsLean.NegProjection KicsLean.NegProjection.Interface
open Cleap.Tests.Negation (Γ0 σ0 σ0_admissible typeCodeOf_Γ0)

/-! ## Valuations for the examples -/

/-- A constant at each root, given by `f`; every argument hole reads `app 0 []`. All values are
nullary, so the valuation is coherent. -/
def σc (f : Path → Nat) : Valuation
  | .prog p => .app (f p) []
  | .arg _ _ => .app 0 []

theorem σc_admissible (f : Path → Nat) : Admissible Γ0 (σc f) :=
  ⟨fun i t h => by cases i <;> simp [σc, GTerm.arity, GTerm.args] at h,
   fun i s h => by simp [typeCodeOf_Γ0 i] at h⟩

/-- Root `[0]` holds `x`, root `[1]` holds `y`, every other root `0`. -/
def σv (x y : Nat) : Valuation := σc fun p => if p = [0] then x else if p = [1] then y else 0

theorem σv_admissible (x y : Nat) : Admissible Γ0 (σv x y) := σc_admissible _

/-- The ID of the root `[0]`. -/
abbrev xr : ID := .prog [0]

/-- The ID of the root `[1]`. -/
abbrev yr : ID := .prog [1]

/-- The numeral `n`, as a nullary term. -/
abbrev num (n : Nat) : GTerm := .app n []

@[simp] theorem σv_x (x y : Nat) : σv x y xr = num x := rfl
@[simp] theorem σv_y (x y : Nat) : σv x y yr = num y := rfl

theorem num_ne {m n : Nat} (h : m ≠ n) : num m ≠ num n := fun e => h (GTerm.app.inj e).1

/-- The interface whose one public root is `x`'s. -/
def Xx : Interface := ⟨[[0]]⟩

/-! ## H3: the split by a weak excluded middle (NEG2.2) -/

/-- Exact evidence for a proposition on valuations: positive `G`, negative `¬ G`. -/
def ofProp (A : Valuation → Prop) (G : Valuation → Prop) : EvidenceOn A where
  pos := G
  neg σ := ¬ G σ
  disj _ _ hn hp := hn hp

theorem ofProp_sound (A G : Valuation → Prop) : (ofProp A G).Sound G := fun _ _ => ⟨id, id⟩

theorem ofProp_negComplete (A G : Valuation → Prop) : (ofProp A G).NegComplete G :=
  fun _ _ => id

/-- The weak excluded middle of an excluded middle holds with no axiom: its double negation is
provable. -/
theorem wem_em (p : Prop) : ¬ (p ∨ ¬ p) ∨ ¬¬ (p ∨ ¬ p) :=
  .inr fun h => h (.inr fun hp => h (.inl hp))

/-- **H3.** For any propositions `p` and `q`, with no decision of either: the first source is
`p ∨ ¬ p`, the second `q`. A refuted conjunction gets negative evidence, through the weak
excluded middle of the first source (`NegComplete.and_of_wem`). -/
theorem h3_split (p q : Prop) :
    ((ofProp (Admissible Γ0) fun _ => p ∨ ¬ p).and (ofProp (Admissible Γ0) fun _ => q)).NegComplete
      (fun _ => (p ∨ ¬ p) ∧ q) :=
  NegComplete.and_of_wem (fun _ _ => wem_em p) (ofProp_negComplete _ _) (ofProp_negComplete _ _)

/-- H3: the route of a decision would decide `p` itself: a decision of the first source for every
`p` is the excluded middle for every proposition, which no axiom of this project supplies. -/
theorem h3_decision_is_em :
    (∀ p : Prop, (p ∨ ¬ p) ∨ ¬ (p ∨ ¬ p)) ↔ ∀ p : Prop, p ∨ ¬ p :=
  ⟨fun h p => (h p).elim id (fun hn => absurd (.inr fun hp => hn (.inl hp)) hn),
   fun h p => .inl (h p)⟩

/-- H2 at `ofProp`: the splitting law and the negative completeness of the conjunction are the
same statement. -/
theorem h2_iff_instance (p q : Prop) :
    ((ofProp (Admissible Γ0) fun _ => p).and (ofProp (Admissible Γ0) fun _ => q)).NegComplete
        (fun _ => p ∧ q) ↔
      ∀ σ, Admissible Γ0 σ → ¬ (p ∧ q) → ¬ p ∨ ¬ q :=
  NegComplete.and_iff (ofProp_sound _ _) (ofProp_sound _ _) (ofProp_negComplete _ _)
    (ofProp_negComplete _ _)

/-- H2, reverse polarity, at `ofPos`: positive completeness against `¬¬ G` is stability. -/
theorem h2_reverse (p : Prop) :
    (¬¬ p → (ofPos (Admissible Γ0) fun _ => p).pos σ0) ↔ (¬¬ p → p) :=
  negComplete_not_iff_stable (P := ofPos (Admissible Γ0) fun _ => p) id id

/-! ## H5: the hidden bit (NEG2.4) -/

/-- Positive evidence: the private bit at root `[0]` is 0. -/
def bitPos : Answer := ⟨true, fun σ => σ xr = num 0⟩

/-- Negative evidence: the bit is 1. -/
def bitNeg : Answer := ⟨false, fun σ => σ xr = num 1⟩

/-- The two answers. -/
def bitAns (a : Answer) : Prop := a = bitPos ∨ a = bitNeg

/-- **H5**, first half: disjoint at every full valuation. -/
theorem h5_disjoint_full (σ : Valuation) : ¬ (bitPos.sat σ ∧ bitNeg.sat σ) := fun ⟨h0, h1⟩ =>
  num_ne (by decide : (0 : Nat) ≠ 1) (h0.symm.trans h1)

/-- With the bit public, they are sound against `bit = 0`, which reads only the public root. -/
theorem h5_sound_public :
    Xx.Invariant (fun σ => σ xr = num 0) ∧ AnswersSound (Admissible Γ0) bitAns (fun σ => σ xr = num 0) :=
  ⟨fun σ τ hag h => (hag xr (by simp [Xx, rootOf])).symm.trans h,
   fun a hm σ _ hs => by
    rcases hm with rfl | rfl
    · exact hs
    · exact fun h0 => h5_disjoint_full σ ⟨h0, hs⟩⟩

/-- **H5**, second half: projected to the empty interface, both relations hold at every public
valuation. -/
theorem h5_both (ρ : Valuation) :
    Rel (Admissible Γ0) Interface.none bitAns true ρ ∧
      Rel (Admissible Γ0) Interface.none bitAns false ρ :=
  ⟨⟨bitPos, .inl rfl, rfl, σv 0 0, σv_admissible 0 0, agree_none _ _, rfl⟩,
   ⟨bitNeg, .inr rfl, rfl, σv 1 0, σv_admissible 1 0, agree_none _ _, rfl⟩⟩

/-- **H5**, third half: no source meaning invariant under the empty interface has both answers
sound (by the projection theorem). -/
theorem h5_no_invariant :
    ¬ ∃ G, Interface.none.Invariant G ∧ AnswersSound (Admissible Γ0) bitAns G :=
  fun h => projection_iff.1 h σ0 (h5_both σ0)

/-! ## H6: `x = 3` with `x` public (NEG2.4) -/

/-- Positive answer: `x = 3`. -/
def x3Pos : Answer := ⟨true, fun σ => σ xr = num 3⟩

/-- Negative answer: `x ≠ 3`. -/
def x3Neg : Answer := ⟨false, fun σ => σ xr ≠ num 3⟩

def x3Ans (a : Answer) : Prop := a = x3Pos ∨ a = x3Neg

theorem xr_public : rootOf xr ∈ Xx.roots := by simp [Xx, rootOf]

/-- The source meaning reads only the public root. -/
theorem x3_invariant : Xx.Invariant (fun σ => σ xr = num 3) := fun _ _ hag h =>
  (hag xr xr_public).symm.trans h

theorem x3_sound : AnswersSound (Admissible Γ0) x3Ans (fun σ => σ xr = num 3) :=
  fun a hm _ _ hs => by rcases hm with rfl | rfl <;> exact hs

/-- **H6**: at an admissible public valuation, the positive relation is `x = 3`. -/
theorem h6_pos {ρ : Valuation} (hρ : Admissible Γ0 ρ) :
    Rel (Admissible Γ0) Xx x3Ans true ρ ↔ ρ xr = num 3 :=
  ⟨fun h => (relSound_of_sound x3_invariant x3_sound ρ).1 h,
   fun h => ⟨x3Pos, .inl rfl, rfl, rel1_of_sat Xx hρ h⟩⟩

/-- **H6**: and the negative relation is `x ≠ 3`. -/
theorem h6_neg {ρ : Valuation} (hρ : Admissible Γ0 ρ) :
    Rel (Admissible Γ0) Xx x3Ans false ρ ↔ ρ xr ≠ num 3 :=
  ⟨fun h => (relSound_of_sound x3_invariant x3_sound ρ).2 h,
   fun h => ⟨x3Neg, .inr rfl, rfl, rel1_of_sat Xx hρ h⟩⟩

/-- **H6**: disjoint at every valuation (the projection theorem). -/
theorem h6_disjoint (ρ : Valuation) :
    ¬ (Rel (Admissible Γ0) Xx x3Ans true ρ ∧ Rel (Admissible Γ0) Xx x3Ans false ρ) :=
  projection x3_invariant x3_sound ρ

/-- **H6**: together exhaustive at admissible valuations, since equality of terms is decidable. -/
theorem h6_exhaustive {ρ : Valuation} (hρ : Admissible Γ0 ρ) :
    Rel (Admissible Γ0) Xx x3Ans true ρ ∨ Rel (Admissible Γ0) Xx x3Ans false ρ :=
  if h : ρ xr = num 3 then .inl ((h6_pos hρ).2 h) else .inr ((h6_neg hρ).2 h)

/-! ## Y9: a private witness (NEG2.5) -/

/-- `x = 1` with a private witness `y = m`. -/
def witAns (m : Nat) : Answer := ⟨true, fun σ => σ xr = num 1 ∧ σ yr = num m⟩

/-- Y9, first binder: a private witness is existential within one answer. Two answers whose
witnesses differ project to the same relation on the interface; the extension is glued from
the public valuation and a valuation that holds the witness. -/
theorem private_witness (m : Nat) {ρ : Valuation} (hρ : Admissible Γ0 ρ) :
    Rel1 (Admissible Γ0) Xx (witAns m) ρ ↔ ρ xr = num 1 := by
  constructor
  · rintro ⟨σ, _, hag, h, _⟩
    exact (hag xr xr_public).trans h
  · intro h
    refine ⟨Xx.glue ρ (σv 0 m), Xx.glue_admissible hρ (σv_admissible 0 m), agree_glue _ _ _, ?_, ?_⟩
    · rw [glue_public Xx ρ _ xr_public]; exact h
    · rw [glue_private Xx ρ _ (by simp [Xx, rootOf])]; rfl

/-! ## H7: the shared local (NEG2.5) -/

/-- The local at root `[1]` is 0. -/
def loc0 : Answer := ⟨true, fun σ => σ yr = num 0⟩

/-- The local at root `[1]` is 1. -/
def loc1 : Answer := ⟨true, fun σ => σ yr = num 1⟩

/-- **H7**, hidden across the conjunction: one model for both conjuncts; no valuation. -/
theorem h7_shared (ρ : Valuation) : ¬ Rel1 (Admissible Γ0) Interface.none (loc0.conj loc1) ρ :=
  fun ⟨_, _, _, h0, h1⟩ => num_ne (by decide : (0 : Nat) ≠ 1) (h0.symm.trans h1)

/-- **H7**, hidden in each conjunct apart: a valuation satisfies both projections. -/
theorem h7_apart :
    Rel1 (Admissible Γ0) Interface.none loc0 σ0 ∧ Rel1 (Admissible Γ0) Interface.none loc1 σ0 :=
  ⟨⟨σv 0 0, σv_admissible 0 0, agree_none _ _, rfl⟩,
   ⟨σv 0 1, σv_admissible 0 1, agree_none _ _, rfl⟩⟩

/-- H7: so `rel1_conj` has no converse. -/
theorem h7_no_converse :
    ¬ ∀ ρ, Rel1 (Admissible Γ0) Interface.none loc0 ρ → Rel1 (Admissible Γ0) Interface.none loc1 ρ →
      Rel1 (Admissible Γ0) Interface.none (loc0.conj loc1) ρ :=
  fun h => h7_shared σ0 (h σ0 h7_apart.1 h7_apart.2)

/-! ## H8: a source existential (NEG2.5) -/

/-- Exact evidence for `t σ = y + 1`, one instance of `∃ y, t σ = y + 1`. -/
def succInst (t : Valuation → Nat) (y : Nat) : EvidenceOn (Admissible Γ0) :=
  ofProp _ fun σ => t σ = y + 1

/-- The source existential `∃ y, t σ = y + 1` (`doc/NEGATION.md`: `¬ (∃ y, x = succ y)`). -/
def isSucc (t : Valuation → Nat) : EvidenceOn (Admissible Γ0) := ex (succInst t)

theorem isSucc_sound (t : Valuation → Nat) : (isSucc t).Sound (fun σ => ∃ y, t σ = y + 1) :=
  Sound.ex fun _ => ofProp_sound _ _

/-- **H8**: negative evidence for the existential is negative evidence for every instance, and
here that is exactly `x = 0`: the local `y` under the negation. -/
theorem h8_neg_iff (t : Valuation → Nat) (σ : Valuation) :
    (isSucc t).neg σ ↔ t σ = 0 :=
  ⟨fun h => match hx : t σ with
      | 0 => rfl
      | n + 1 => absurd hx (h n),
   fun h y hy => by omega⟩

/-- **H8**: one refuted instance isn't negative evidence. At `x = 3` the instance `y = 0` is
refuted, the existential has no negative evidence, and its source holds; hiding `y` after the
one disequality would claim `x ≠ y + 1` for some `y`, true at every `x` (`scope_pair`). -/
theorem h8_one_instance :
    (succInst (fun _ => 3) 0).neg σ0 ∧ ¬ (isSucc fun _ => 3).neg σ0 ∧
      (isSucc fun _ => 3).pos σ0 ∧ (∀ x : Nat, ∃ y, x ≠ y + 1) :=
  ⟨by simp [succInst, ofProp], fun h => h 2 rfl, ⟨2, rfl⟩,
   fun x => (Cleap.Tests.Negation.scope_pair x).2⟩

/-! ## H9, H10: coverage (NEG2.6) -/

/-- No answers at all. -/
def noAns (_ : Answer) : Prop := False

theorem noAns_sound (G : Valuation → Prop) : AnswersSound (Admissible Γ0) noAns G :=
  fun _ h => h.elim

/-- **H9**: the empty answer set covers the specification defined by its own successes. -/
theorem h9_vacuous :
    Covers (project (Admissible Γ0) Xx noAns (fun σ => σ xr = num 3) x3_invariant (noAns_sound _))
      (Rel (Admissible Γ0) Xx noAns) :=
  project_covers_self _ _

/-- **H9**: and doesn't cover an independent specification, the exact evidence for `x = 3`. -/
theorem h9_independent :
    ¬ Covers (ofProp (Admissible Γ0) fun σ => σ xr = num 3) (Rel (Admissible Γ0) Xx noAns) :=
  fun h => ((h (σv 3 0) (σv_admissible 3 0)).1 rfl).elim fun _ ⟨hm, _⟩ => hm

/-- The source of H10: `x` is 0 or 1. -/
def G01 (σ : Valuation) : Prop := σ xr = num 0 ∨ σ xr = num 1

/-- The rule set before: one positive rule, `x = 0`. -/
def rules0 : EvidenceOn (Admissible Γ0) := ofPos _ fun σ => σ xr = num 0

/-- The old answers: `x = 0`. -/
def oldAns (a : Answer) : Prop := a = ⟨true, fun σ => σ xr = num 0⟩

theorem oldAns_sound : AnswersSound (Admissible Γ0) oldAns G01 :=
  fun a hm _ _ hs => by subst hm; exact .inl hs

theorem oldAns_covers : Covers rules0 (Rel (Admissible Γ0) Xx oldAns) := fun _ hρ =>
  ⟨fun h => ⟨_, rfl, rfl, rel1_of_sat Xx hρ h⟩, False.elim⟩

/-- The rule set after a sound rule is added: `x = 1`. -/
def rules1 : EvidenceOn (Admissible Γ0) :=
  rules0.extend (fun σ => σ xr = num 1) (fun _ => False) (fun _ _ hn _ => hn.elim id id)

theorem rules1_sound : rules1.Sound G01 := fun _ _ =>
  ⟨fun h => h.elim .inl .inr, fun h _ => h.elim id id⟩

/-- **H10 (Y2).** After the sound rule is added, the old answers are still sound, and they no
longer cover the rules: `x = 1` has positive evidence and no answer. -/
theorem h10 :
    AnswersSound (Admissible Γ0) oldAns G01 ∧ Covers rules0 (Rel (Admissible Γ0) Xx oldAns) ∧
      rules1.Sound G01 ∧ ¬ Covers rules1 (Rel (Admissible Γ0) Xx oldAns) :=
  ⟨oldAns_sound, oldAns_covers, rules1_sound, fun h =>
    ((h (σv 1 0) (σv_admissible 1 0)).1 (.inr rfl)).elim fun _ ⟨hm, _, σ, _, hag, hs⟩ => by
      subst hm
      exact num_ne (by decide : (1 : Nat) ≠ 0) ((hag xr xr_public).trans hs)⟩

/-! ## C2: an empty domain -/

/-- The empty domain. -/
def none' (_ : Valuation) : Prop := False

/-- Over the empty domain even a pair with both evidences everywhere is evidence. -/
def both : EvidenceOn none' := ⟨fun _ => True, fun _ => True, fun _ h => h.elim⟩

/-- **C2**: every law holds, vacuously: soundness against a source and its negation, exactness,
both completeness halves; the witness claim of Y3 is refused. -/
theorem c2_empty (G : Valuation → Prop) :
    both.Sound G ∧ both.Sound (fun σ => ¬ G σ) ∧ both.Exact G ∧ both.PosComplete G ∧
      both.NegComplete G ∧ Stable none' G ∧ ¬ both.Witnessed ∧ ¬ HasValuation none' :=
  ⟨sound_of_empty (fun _ h => h) G, sound_of_empty (fun _ h => h) _, fun _ h => h.elim,
   fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim, not_witnessed_of_empty fun _ h => h,
   fun ⟨_, h⟩ => h⟩

/-- C2: over the admissible valuations of `Γ0` the witness claim holds. -/
theorem c2_inhabited : (ofPos (Admissible Γ0) fun _ => True).Witnessed :=
  ⟨σ0, σ0_admissible, trivial⟩

/-! ## C3: a registry of claims, keyed by source or by normalised program -/

namespace Registry

/-- A source proposition, as syntax: an atom or a strong negation. -/
inductive Src where
  | atom (n : Nat)
  | neg (s : Src)
  deriving DecidableEq, Repr

/-- Polarity normalised for execution (Y5): an atom and the parity of the negations. -/
def norm : Src → Nat × Bool
  | .atom n => (n, true)
  | .neg s => let (n, b) := norm s; (n, !b)

/-- A claim: which completeness half, and the premise it carries. -/
structure Claim where
  half : String
  premise : String
  deriving DecidableEq, Repr

/-- Insert into an association list, replacing an entry with the same key. -/
def insert {K : Type} [DecidableEq K] (k : K) (v : Claim) : List (K × Claim) → List (K × Claim)
  | [] => [(k, v)]
  | (k', v') :: r => if k = k' then (k, v) :: r else (k', v') :: insert k v r

/-- Two claims of positive completeness: for the atom, with no premise; for its double negation,
with stability (H2, reverse polarity). -/
def claims : List (Src × Bool × Claim) :=
  [(.atom 0, true, ⟨"posComplete", "none"⟩),
   (.neg (.neg (.atom 0)), true, ⟨"posComplete", "Stable"⟩)]

/-- Keyed by the normalised program and the sign. -/
def byProgram : List (((Nat × Bool) × Bool) × Claim) :=
  claims.foldl (fun r (s, b, c) => insert (norm s, b) c r) []

/-- Keyed by the source proposition and the sign (Y5). -/
def bySource : List ((Src × Bool) × Claim) :=
  claims.foldl (fun r (s, b, c) => insert (s, b) c r) []

/-- **C3**: the two sources normalise to one program, so keyed by program the claims collide and
the stability premise of one is lost or replaces the other; keyed by source both are kept. -/
theorem c3 :
    norm (.atom 0) = norm (.neg (.neg (.atom 0))) ∧ byProgram.length = 1 ∧
      bySource.length = 2 ∧
      bySource = [((.atom 0, true), ⟨"posComplete", "none"⟩),
                  ((.neg (.neg (.atom 0)), true), ⟨"posComplete", "Stable"⟩)] := by
  decide

end Registry

/-! ## C5: NEG1's theorems in their old statements -/

/-! Each old statement of `KicsLean/Negation.lean` at step NEG1, over a typing context, is
proved by applying the generalised theorem at the domain `Admissible Γ`, with its arguments in
the old order. A changed statement would fail to type-check here. The names moved from
`KicsLean.Evidence` to `KicsLean.EvidenceOn` (H1). -/

namespace C5

example {Γ : TypingCtx} (P Q : Evidence Γ) {σ : Valuation} (ha : Admissible Γ σ) :
    ¬ ((P.and Q).neg σ ∧ (P.and Q).pos σ) :=
  @EvidenceOn.and_disjoint (Admissible Γ) P Q σ ha

example {Γ : TypingCtx} (P Q : Evidence Γ) {σ : Valuation} (ha : Admissible Γ σ) :
    ¬ ((P.or Q).neg σ ∧ (P.or Q).pos σ) :=
  @EvidenceOn.or_disjoint (Admissible Γ) P Q σ ha

example {Γ : TypingCtx} (P : Evidence Γ) {σ : Valuation} (ha : Admissible Γ σ) :
    ¬ ((~P).neg σ ∧ (~P).pos σ) :=
  @EvidenceOn.not_disjoint (Admissible Γ) P σ ha

example {Γ : TypingCtx} (P : Evidence Γ) : ~(~P) = P :=
  @EvidenceOn.not_not (Admissible Γ) P

example {Γ : TypingCtx} (P Q : Evidence Γ) : ~(P.and Q) = (~P).or (~Q) :=
  @EvidenceOn.not_and (Admissible Γ) P Q

example {Γ : TypingCtx} (P Q : Evidence Γ) : ~(P.or Q) = (~P).and (~Q) :=
  @EvidenceOn.not_or (Admissible Γ) P Q

example {Γ : TypingCtx} {P : Evidence Γ} {σ : Valuation} (h : P.Undet σ) : (P.or (~P)).Undet σ :=
  @EvidenceOn.undet_em (Admissible Γ) P σ h

example {Γ : TypingCtx} {P : Evidence Γ} {σ : Valuation} (h : P.Undet σ) :
    (P.and (~P)).Undet σ :=
  @EvidenceOn.undet_contra (Admissible Γ) P σ h

example {Γ : TypingCtx} (P : Evidence Γ) {σ : Valuation} (ha : Admissible Γ σ) :
    ¬ (P.and (~P)).pos σ :=
  @EvidenceOn.contra_pos_false (Admissible Γ) P σ ha

example {Γ : TypingCtx} {P Q : Evidence Γ} {G H : Valuation → Prop} (hP : P.Sound G) (hQ : Q.Sound H) : (P.and Q).Sound (fun σ => G σ ∧ H σ) :=
  @EvidenceOn.Sound.and (Admissible Γ) P Q G H hP hQ

example {Γ : TypingCtx} {P Q : Evidence Γ} {G H : Valuation → Prop} (hP : P.Sound G) (hQ : Q.Sound H) : (P.or Q).Sound (fun σ => G σ ∨ H σ) :=
  @EvidenceOn.Sound.or (Admissible Γ) P Q G H hP hQ

example {Γ : TypingCtx} {P : Evidence Γ} {G : Valuation → Prop} (hP : P.Sound G) :
    (~P).Sound (fun σ => ¬ G σ) :=
  @EvidenceOn.Sound.not (Admissible Γ) P G hP

example {Γ : TypingCtx} {P : Evidence Γ} {G : Valuation → Prop} :
    P.Exact G ↔ (∀ σ, Admissible Γ σ → P.pos σ → G σ) ∧ P.PosComplete G :=
  @EvidenceOn.exact_iff (Admissible Γ) P G

example {Γ : TypingCtx} {P Q : Evidence Γ} {G H : Valuation → Prop} (hP : P.Exact G) (hQ : Q.Exact H) : (P.and Q).Exact (fun σ => G σ ∧ H σ) :=
  @EvidenceOn.Exact.and (Admissible Γ) P Q G H hP hQ

example {Γ : TypingCtx} {P Q : Evidence Γ} {G H : Valuation → Prop} (hP : P.Exact G) (hQ : Q.Exact H) : (P.or Q).Exact (fun σ => G σ ∨ H σ) :=
  @EvidenceOn.Exact.or (Admissible Γ) P Q G H hP hQ

example {Γ : TypingCtx} {P : Evidence Γ} {G : Valuation → Prop} (hP : P.Exact G) :
    ∀ σ, Admissible Γ σ → ((~P).neg σ ↔ G σ) :=
  @EvidenceOn.Exact.not_neg (Admissible Γ) P G hP

example {Γ : TypingCtx} {P : Evidence Γ} {G : Valuation → Prop} :
    (~P).PosComplete (fun σ => ¬ G σ) ↔ P.NegComplete G :=
  @EvidenceOn.posComplete_not_iff (Admissible Γ) P G

example {Γ : TypingCtx} {P : Evidence Γ} {G : Valuation → Prop} :
    (~P).NegComplete (fun σ => ¬ G σ) ↔ ∀ σ, Admissible Γ σ → ¬¬ G σ → P.pos σ :=
  @EvidenceOn.negComplete_not_iff (Admissible Γ) P G

example {Γ : TypingCtx} {G : Valuation → Prop} [∀ σ, Decidable (G σ)] : Stable (Admissible Γ) G :=
  @EvidenceOn.stable_of_decidable (Admissible Γ) G _

example {Γ : TypingCtx} {P : Evidence Γ} {G : Valuation → Prop} (hP : P.PosComplete G) (hs : Stable (Admissible Γ) G) : (~P).NegComplete (fun σ => ¬ G σ) :=
  @EvidenceOn.PosComplete.not_neg (Admissible Γ) P G hP hs

example {Γ : TypingCtx} {P : Evidence Γ} {G : Valuation → Prop} [∀ σ, Decidable (G σ)] (hP : P.PosComplete G) : (~P).NegComplete (fun σ => ¬ G σ) :=
  @EvidenceOn.PosComplete.not_neg_of_decidable (Admissible Γ) P G _ hP

example {Γ : TypingCtx} (G : Valuation → Prop) : (ofPos (Admissible Γ) G).Exact G :=
  @EvidenceOn.ofPos_exact (Admissible Γ) G

example {Γ : TypingCtx} (G : Valuation → Prop) :
    (~(ofPos (Admissible Γ) G)).NegComplete (fun σ => ¬ G σ) ↔ Stable (Admissible Γ) G :=
  @EvidenceOn.ofPos_not_negComplete_iff (Admissible Γ) G

example {Γ : TypingCtx} {P Q : Evidence Γ} {G H : Valuation → Prop} {σ : Valuation} (ha : Admissible Γ σ) (hdec : G σ ∨ ¬ G σ) (hP : P.NegComplete G) (hQ : Q.NegComplete H) (h : ¬ (G σ ∧ H σ)) : (P.and Q).neg σ :=
  @EvidenceOn.neg_and_of_refuted (Admissible Γ) P Q G H σ ha hdec hP hQ h

example {Γ : TypingCtx} (P : Evidence Γ) (G : Valuation → Prop) (hP : P.Sound G) :
    (weakNot P G hP).Sound (fun σ => ¬ G σ) :=
  @EvidenceOn.weakNot_sound (Admissible Γ) P G hP

example {Γ : TypingCtx} (P : Evidence Γ) (G : Valuation → Prop) (hP : P.Sound G) {σ : Valuation} (hg : ¬ G σ) (hn : ¬ P.neg σ) :
    (weakNot P G hP).pos σ ∧ ¬ P.neg σ :=
  @EvidenceOn.weakNot_swap_fails (Admissible Γ) P G hP σ hg hn

example {Γ : TypingCtx} (P : Evidence Γ) (G : Valuation → Prop) (hP : P.Sound G) {σ : Valuation} (hg : G σ) (hp : ¬ P.pos σ) :
    (weakNot (weakNot P G hP) (fun σ => ¬ G σ) (weakNot_sound P G hP)).pos σ ∧ ¬ P.pos σ :=
  @EvidenceOn.weakNot_involution_fails (Admissible Γ) P G hP σ hg hp

example {Γ : TypingCtx} {P Q : Evidence Γ} {G H : Valuation → Prop} (hP : P.PosComplete G) (hQ : Q.PosComplete H) : (P.and Q).PosComplete (fun σ => G σ ∧ H σ) :=
  @EvidenceOn.PosComplete.and (Admissible Γ) P Q G H hP hQ

example {Γ : TypingCtx} {P Q : Evidence Γ} {G H : Valuation → Prop} (hP : P.PosComplete G) (hQ : Q.PosComplete H) : (P.or Q).PosComplete (fun σ => G σ ∨ H σ) :=
  @EvidenceOn.PosComplete.or (Admissible Γ) P Q G H hP hQ

example {Γ : TypingCtx} {P Q : Evidence Γ} {G H : Valuation → Prop} (hP : P.NegComplete G) (hQ : Q.NegComplete H) : (P.or Q).NegComplete (fun σ => G σ ∨ H σ) :=
  @EvidenceOn.NegComplete.or (Admissible Γ) P Q G H hP hQ

example {Γ : TypingCtx} {P Q : Evidence Γ} {G H : Valuation → Prop} (hdec : ∀ σ, Admissible Γ σ → G σ ∨ ¬ G σ) (hP : P.NegComplete G) (hQ : Q.NegComplete H) : (P.and Q).NegComplete (fun σ => G σ ∧ H σ) :=
  @EvidenceOn.NegComplete.and (Admissible Γ) P Q G H hdec hP hQ

example {Γ : TypingCtx} {Γ' : TypingCtx} (h : ∀ σ, Admissible Γ' σ → Admissible Γ σ) (P Q : Evidence Γ) : (P.and Q).restrict h = (P.restrict h).and (Q.restrict h) :=
  @EvidenceOn.restrict_and (Admissible Γ) (Admissible Γ') h P Q

example {Γ : TypingCtx} {Γ' : TypingCtx} (h : ∀ σ, Admissible Γ' σ → Admissible Γ σ) (P Q : Evidence Γ) : (P.or Q).restrict h = (P.restrict h).or (Q.restrict h) :=
  @EvidenceOn.restrict_or (Admissible Γ) (Admissible Γ') h P Q

example {Γ : TypingCtx} {Γ' : TypingCtx} (h : ∀ σ, Admissible Γ' σ → Admissible Γ σ) (P : Evidence Γ) : (~P).restrict h = ~(P.restrict h) :=
  @EvidenceOn.restrict_not (Admissible Γ) (Admissible Γ') h P

example {Γ : TypingCtx} {Γ' : TypingCtx} (h : ∀ σ, Admissible Γ' σ → Admissible Γ σ) {P : Evidence Γ} {G : Valuation → Prop} (hP : P.Sound G) : (P.restrict h).Sound G :=
  @EvidenceOn.Sound.restrict (Admissible Γ) (Admissible Γ') h P G hP

example {Γ : TypingCtx} (P : Evidence Γ) (pos' neg' : Valuation → Prop) (hcons) (σ : Valuation) :
    (P.pos σ → (P.extend pos' neg' hcons).pos σ) ∧
      (P.neg σ → (P.extend pos' neg' hcons).neg σ) :=
  @EvidenceOn.extend_keeps (Admissible Γ) P pos' neg' hcons σ

example {Γ : TypingCtx} {P : Evidence Γ} {G : Valuation → Prop} (hP : P.Sound G) {pos' neg' : Valuation → Prop} (hpos : ∀ σ, Admissible Γ σ → pos' σ → G σ) (hneg : ∀ σ, Admissible Γ σ → neg' σ → ¬ G σ) (hcons) :
    (P.extend pos' neg' hcons).Sound G :=
  @EvidenceOn.Sound.extend (Admissible Γ) P G hP pos' neg' hpos hneg hcons

example {Γ : TypingCtx} {P : Evidence Γ} {G : Valuation → Prop} (hP : P.Sound G) {pos' neg' : Valuation → Prop} (hpos : ∀ σ, Admissible Γ σ → pos' σ → G σ) (hneg : ∀ σ, Admissible Γ σ → neg' σ → ¬ G σ) :
    ∀ σ, Admissible Γ σ → (P.neg σ ∨ neg' σ) → (P.pos σ ∨ pos' σ) → False :=
  @EvidenceOn.consistent_of_sound (Admissible Γ) P G hP pos' neg' hpos hneg

example {Γ : TypingCtx} (G : Valuation → Prop) : (empty (Admissible Γ)).Sound G :=
  @EvidenceOn.empty_sound (Admissible Γ) G

example {Γ : TypingCtx} {P : Evidence Γ} {G : Valuation → Prop} {σ : Valuation} (hc : G σ → P.pos σ) (he : ¬ P.pos σ) : ¬ G σ :=
  @EvidenceOn.refute_of_empty (Admissible Γ) P G σ hc he

example {Γ : TypingCtx} {P : Evidence Γ} {G : Valuation → Prop} (hc : P.PosComplete G) {σ : Valuation} (ha : Admissible Γ σ) (he : ¬ P.pos σ) : ¬ G σ :=
  @EvidenceOn.PosComplete.refute (Admissible Γ) P G hc σ ha he


end C5

/-! ## C1, C4: axioms and vocabulary of the new and changed modules -/

open Cleap.Tests.Negation.Check

/--
info: KicsLean.NegProjection: 75 declarations; axioms [propext]
Answer.mk.injEq: #[propext]
Interface.mk.injEq: #[propext]
-/
#guard_msgs in #eval axiomReport `KicsLean.NegProjection
/--
info: Cleap.Tests.NegProjection: 119 declarations; axioms [propext, Quot.sound]
c2_inhabited: #[propext]
h10: #[propext]
h5_both: #[propext]
h5_no_invariant: #[propext]
h5_sound_public: #[propext]
h6_disjoint: #[propext]
h6_exhaustive: #[propext]
h6_neg: #[propext]
h6_pos: #[propext]
h7_apart: #[propext]
h7_no_converse: #[propext]
h8_neg_iff: #[propext, Quot.sound]
h8_one_instance: #[propext, Quot.sound]
h9_independent: #[propext]
h9_vacuous: #[propext]
private_witness: #[propext]
x3_invariant: #[propext]
xr_public: #[propext]
σc_admissible: #[propext]
σv_admissible: #[propext]
Registry.instReprClaim: #[propext]
Registry.instReprClaim.repr: #[propext]
Registry.Claim.mk.injEq: #[propext]
Registry.Src.atom.injEq: #[propext]
Registry.Src.neg.injEq: #[propext]
-/
#guard_msgs in #eval axiomReport `Cleap.Tests.NegProjection
/--
info: KicsLean.NegProjection: 0 statements about evidence production []
-/
#guard_msgs in #eval vocabularyReport `KicsLean.NegProjection
/--
info: Cleap.Tests.NegProjection: 0 statements about evidence production []
-/
#guard_msgs in #eval vocabularyReport `Cleap.Tests.NegProjection

end Cleap.Tests.NegProjection
