import KicsLean.Negation
import Lean

/-!
# Cleap.Tests.Negation: examples of evidence for two polarities (step NEG1)

doc/TASK-NEG1.md: L8–L11 (NEG1.4, NEG1.5) and tests C1–C4, over the definitions of
`KicsLean/Negation.lean`.

* L8: an open predicate `bird` with one positive rule (Tweety) and no negative rule: Fred is
  undetermined, and the evidence is sound in a world where Fred is a bird and in one where he
  isn't.
* L9: the rule "every bird has wings" and evidence that Fred has no wings: negative evidence for
  `bird Fred`, sound, with Tweety's positive evidence kept.
* L10: `Even` by its two constructors: exact; negative evidence for `Even 3` by inversion.
* L11: two pairs empty at every valuation, each sound for a true and for a false source.
* C2, C3: the scope pair and the coin of `doc/NEGATION.md`.
* C1: axioms pinned. C4: no declaration of either module mentions a constant named for fuel,
  search, probes or solvers in its statement.
-/

namespace Cleap.Tests.Negation

open KicsLean KicsLean.EvidenceOn

/-! ## An admissible valuation for the examples -/

/-- The context of the examples: no data root, so every coherent valuation is admissible. Their
goals are ground; the valuation is the one the evidence is compared at. -/
def Γ0 : TypingCtx := fun _ => none

/-- Every ID reads the constant `app 0 []`. -/
def σ0 : Valuation := fun _ => .app 0 []

theorem typeCodeOf_Γ0 : ∀ i : ID, typeCodeOf Γ0 i = none
  | .prog _ => rfl
  | .arg _ i => by simp [typeCodeOf, typeCodeOf_Γ0 i]

theorem σ0_admissible : Admissible Γ0 σ0 :=
  ⟨fun _ t h => absurd h (by simp [σ0, GTerm.arity, GTerm.args]),
   fun i s h => by simp [typeCodeOf_Γ0 i] at h⟩

/-! ## L8, L9: Fred and Tweety (NEG1.4) -/

/-- The individuals. -/
inductive Ind where
  | tweety
  | fred
  deriving DecidableEq

/-- The open predicate `bird`: one positive rule, for Tweety; no negative rule. -/
def bird (x : Ind) : Evidence Γ0 where
  pos _ := x = .tweety
  neg _ := False
  disj _ _ h _ := h

/-- L8: for Fred, undetermined. -/
theorem bird_fred_undet : (bird .fred).Undet σ0 :=
  ⟨fun h => (nomatch h), fun h => h⟩

/-- A world in which every individual is a bird, Fred included. -/
def birdAll (_ : Ind) : Valuation → Prop := fun _ => True

/-- A world in which only Tweety is a bird. -/
def birdTweety (x : Ind) : Valuation → Prop := fun _ => x = .tweety

/-- L8: the evidence is sound in both worlds, though they disagree about Fred. -/
theorem bird_sound_all (x : Ind) : (bird x).Sound (birdAll x) := fun _ _ =>
  ⟨fun _ => trivial, False.elim⟩

theorem bird_sound_tweety (x : Ind) : (bird x).Sound (birdTweety x) := fun _ _ =>
  ⟨id, False.elim⟩

theorem worlds_disagree_on_fred : birdAll .fred σ0 ∧ ¬ birdTweety .fred σ0 :=
  ⟨trivial, fun h => nomatch h⟩

/-- Evidence about wings: the rule "every bird has wings" gives Tweety's; the added fact says
Fred has none. -/
def wings (x : Ind) : Evidence Γ0 where
  pos _ := x = .tweety
  neg _ := x = .fred
  disj _ _ hn hp := by subst hn; exact nomatch hp

/-- The source of `wings` in the world where only Tweety is a bird and birds have wings. -/
def wingsTweety (x : Ind) : Valuation → Prop := fun _ => x = .tweety

theorem wings_sound (x : Ind) : (wings x).Sound (wingsTweety x) := fun _ _ =>
  ⟨id, fun hn hp => by subst hn; exact nomatch hp⟩

/-- The rule "every bird has wings", in the source. -/
theorem birds_have_wings (x : Ind) (σ : Valuation) : birdTweety x σ → wingsTweety x σ := id

/-- L9: `bird` grown by the contrapositive of the rule: no wings, so not a bird. -/
def bird2 (x : Ind) : Evidence Γ0 :=
  (bird x).extend (fun _ => False) (wings x).neg
    (consistent_of_sound (bird_sound_tweety x) (fun _ _ => False.elim)
      (fun σ ha hn hb => (wings_sound x σ ha).2 hn (birds_have_wings x σ hb)))

/-- L9: negative evidence for `bird Fred`. -/
theorem bird2_fred_neg : (bird2 .fred).neg σ0 := .inr rfl

/-- L9: it is sound, against the world where only Tweety is a bird. -/
theorem bird2_sound (x : Ind) : (bird2 x).Sound (birdTweety x) :=
  Sound.extend (bird_sound_tweety x) (fun _ _ => False.elim)
    (fun σ ha hn hb => (wings_sound x σ ha).2 hn (birds_have_wings x σ hb)) _

/-- L9 (W9): Tweety's positive evidence is kept. -/
theorem bird2_tweety_pos : (bird2 .tweety).pos σ0 :=
  ((bird .tweety).extend_keeps _ _ _ σ0).1 rfl

/-- L9: the refutation needs the consistent world: the grown evidence isn't sound in the world
where Fred is a bird. -/
theorem bird2_not_sound_all : ¬ (bird2 .fred).Sound (birdAll .fred) := fun h =>
  (h σ0 σ0_admissible).2 bird2_fred_neg trivial

/-! ## L10: `Even` by its constructors (NEG1.4) -/

/-- `Even`, by its two constructors. -/
inductive Even : Nat → Prop where
  | zero : Even 0
  | add2 {n : Nat} : Even n → Even (n + 2)

/-- The dual rules: one, and closure under adding two. -/
inductive NotEven : Nat → Prop where
  | one : NotEven 1
  | add2 {n : Nat} : NotEven n → NotEven (n + 2)

/-- Inversion: the two sets of rules never meet. -/
theorem notEven_not_even : ∀ {n : Nat}, NotEven n → ¬ Even n
  | _, .one, h => nomatch h
  | _, .add2 hn, .add2 he => notEven_not_even hn he

/-- Every number is derived by one of the two sets of rules. -/
theorem even_or_notEven : ∀ n : Nat, Even n ∨ NotEven n
  | 0 => .inl .zero
  | 1 => .inr .one
  | n + 2 => (even_or_notEven n).elim (fun h => .inl (.add2 h)) (fun h => .inr (.add2 h))

/-- Evidence for `Even (t σ)`: the constructors positively, the dual rules negatively. -/
def evenEv (t : Valuation → Nat) : Evidence Γ0 where
  pos σ := Even (t σ)
  neg σ := NotEven (t σ)
  disj _ _ hn hp := notEven_not_even hn hp

/-- L10: exact. -/
theorem evenEv_exact (t : Valuation → Nat) : (evenEv t).Exact (fun σ => Even (t σ)) :=
  fun _ _ => Iff.rfl

theorem evenEv_sound (t : Valuation → Nat) : (evenEv t).Sound (fun σ => Even (t σ)) :=
  fun _ _ => ⟨id, notEven_not_even⟩

/-- Both completeness halves hold here, since the rules are closed. -/
theorem evenEv_negComplete (t : Valuation → Nat) :
    (evenEv t).NegComplete (fun σ => Even (t σ)) := fun σ _ h =>
  (even_or_notEven (t σ)).resolve_left h

/-- L10: negative evidence for `Even 3`, by inversion through the dual rules. -/
theorem even3_neg : (evenEv fun _ => 3).neg σ0 := NotEven.add2 .one

/-- L10: and Lean's refutation of `Even 3` directly by inversion. -/
theorem not_even3 : ¬ Even 3 := fun | .add2 h => nomatch h

/-! ## L5, L6, L7 at concrete instances -/

/-- L6: an instance where the decision holds, the negative completeness half fails, and no
negative evidence for the conjunction exists: two goals with no evidence at all, refuted by
their sources. -/
theorem split_needs_completeness :
    (False ∨ ¬ False) ∧ ¬ (empty (Admissible Γ0)).NegComplete (fun _ => False) ∧
      ¬ ((empty (Admissible Γ0)).and (empty (Admissible Γ0))).neg σ0 ∧ ¬ (False ∧ False) :=
  ⟨.inr id, fun h => h σ0 σ0_admissible id, fun h => h.elim id id, fun h => h.1⟩

/-- W10: a certified joint refutation of that conjunction exists; it isn't negative evidence. -/
theorem refutation_not_neg :
    JointRefutation (Admissible Γ0) (fun _ => False) (fun _ => False) ∧
      ¬ ((empty (Admissible Γ0)).and (empty (Admissible Γ0))).neg σ0 :=
  ⟨fun _ _ h => h.1, fun h => h.elim id id⟩

/-- L6: with the decision and both completeness halves, the split gives negative evidence. -/
theorem split_even :
    ((evenEv fun _ => 3).and (evenEv fun _ => 2)).neg σ0 :=
  neg_and_of_refuted σ0_admissible (.inr not_even3) (evenEv_negComplete _)
    (evenEv_negComplete _) (fun h => not_even3 h.1)

/-- L5: the negative completeness of `~(ofPos (Admissible Γ0) G)` against `¬ G`, for every constant `G`,
is double-negation elimination for every proposition. -/
theorem ofPos_negComplete_all_iff :
    (∀ p : Prop, (~(ofPos (Admissible Γ0) fun _ => p)).NegComplete (fun _ => ¬ p)) ↔ ∀ p : Prop, ¬¬ p → p :=
  ⟨fun h p => h p σ0 σ0_admissible, fun h p _ _ => h p⟩

/-- L7 (W6) at Fred: in the world where only Tweety is a bird, the rejected reading gives
`~bird Fred` positive evidence that no rule produced, so the swap fails. -/
theorem swap_fails_fred :
    (weakNot (bird .fred) (birdTweety .fred) (bird_sound_tweety .fred)).pos σ0 ∧
      ¬ (bird .fred).neg σ0 :=
  weakNot_swap_fails _ _ _ (fun h => nomatch h) id

/-- L7 at Fred, in the world where every individual is a bird: negating twice under the
rejected reading gives `bird Fred` positive evidence, though `bird` has no rule for Fred. -/
theorem swap_fails :
    (weakNot (weakNot (bird .fred) (birdAll .fred) (bird_sound_all .fred))
        (fun σ => ¬ birdAll .fred σ) (weakNot_sound _ _ _)).pos σ0 ∧ ¬ (bird .fred).pos σ0 :=
  weakNot_involution_fails _ _ _ trivial (fun h => nomatch h)

/-- Under the reading of D43, negating twice gives back `bird Fred` itself (L2). -/
example : ~(~(bird .fred)) = bird .fred := rfl

/-- L3 at Fred: the excluded middle and the contradiction are both undetermined. -/
theorem fred_em_contra :
    ((bird .fred).or (~(bird .fred))).Undet σ0 ∧ ((bird .fred).and (~(bird .fred))).Undet σ0 :=
  ⟨undet_em bird_fred_undet, undet_contra bird_fred_undet⟩

/-! ## L11, L12: what emptiness shows (NEG1.5) -/

/-- L11: two pairs, both empty at every valuation (`empty`, which has no rule, and `bird Fred`,
whose only rule was tried and doesn't apply), each sound for a source that holds and for one that
fails. Emptiness of both polarities is a gap; it refutes nothing. -/
theorem empty_is_gap :
    (∀ σ, (empty (Admissible Γ0)).Undet σ) ∧ (empty (Admissible Γ0)).Sound (fun _ => True) ∧
      (empty (Admissible Γ0)).Sound (fun _ => False) ∧
    (∀ σ, (bird .fred).Undet σ) ∧ (bird .fred).Sound (birdAll .fred) ∧
      (bird .fred).Sound (birdTweety .fred) ∧
    birdAll .fred σ0 ∧ ¬ birdTweety .fred σ0 :=
  ⟨fun _ => ⟨id, id⟩, empty_sound _, empty_sound _,
   fun _ => ⟨fun h => (nomatch h), id⟩, bird_sound_all _, bird_sound_tweety _,
   worlds_disagree_on_fred⟩

/-- Evidence for `Even (t σ)` by computing the remainder: positive when it is 0, negative when it
is 1. -/
def evenRem (t : Valuation → Nat) : Evidence Γ0 where
  pos σ := t σ % 2 = 0
  neg σ := t σ % 2 = 1
  disj _ _ hn hp := by omega

theorem even_rem : ∀ {n : Nat}, Even n → n % 2 = 0
  | _, .zero => rfl
  | _, .add2 h => by have := even_rem h; omega

/-- The positive half of completeness for `evenRem` against `Even`. -/
theorem evenRem_posComplete (t : Valuation → Nat) :
    (evenRem t).PosComplete (fun σ => Even (t σ)) := fun _ _ => even_rem

/-- L12 at `Even 3`: the positive half of completeness and no positive evidence (computed:
`3 % 2 ≠ 0`) refute it. -/
theorem even3_refuted_by_emptiness : ¬ Even 3 :=
  (evenRem_posComplete fun _ => 3).refute σ0_admissible
    (fun h : 3 % 2 = 0 => absurd h (by decide))

/-- L12 needs its completeness premise: without it, `bird Fred` has no positive evidence and is
a bird in one sound world. -/
theorem emptiness_without_completeness :
    ¬ (bird .fred).pos σ0 ∧ birdAll .fred σ0 ∧ ¬ (bird .fred).PosComplete (birdAll .fred) :=
  ⟨fun h => (nomatch h), trivial, fun h => (nomatch h σ0 σ0_admissible trivial)⟩

/-! ## C2, C3: scope (`doc/NEGATION.md`, "Bindings, constraints and scope") -/

/-- C2, side by side: a local `y` under negation gives exactly `x = 0`; a free `y`, hidden after
one disequality, allows every `x`. -/
theorem scope_pair (x : Nat) :
    ((¬ ∃ y, x = y + 1) ↔ x = 0) ∧ (∃ y, x ≠ y + 1) :=
  ⟨⟨fun h => match x, h with
      | 0, _ => rfl
      | n + 1, h => absurd ⟨n, rfl⟩ h,
    fun hx ⟨y, hy⟩ => by subst hx; exact Nat.noConfusion hy⟩,
   ⟨x, fun h => by omega⟩⟩

/-- C3, side by side: an outer choice between 0 and 1 constrained away from 0 selects 1; the
claim that no execution of a fresh local coin returns 0 is false. -/
theorem coin :
    (∀ c : Nat, (c = 0 ∨ c = 1) → c ≠ 0 → c = 1) ∧ ¬ (∀ c ∈ [0, 1], c ≠ 0) :=
  ⟨fun _ h hc => h.resolve_left hc, fun h => h 0 (by simp) rfl⟩

/-! ## C1, C4: axioms and vocabulary of both modules -/

namespace Check

open Lean in
/-- The declarations of a module, without Lean's auxiliary ones. -/
def declsOf (env : Environment) (mod : Name) : Array Name := Id.run do
  let names : Array Name :=
    if mod == env.mainModule then env.constants.map₂.toList.toArray.map (·.1)
    else match env.getModuleIdx? mod with
      | some idx => env.header.moduleData[idx.toNat]!.constNames
      | none => #[]
  let mut out := #[]
  for n in names do
    -- A module's library fact (step I9, `Cleap.Category`) is not a statement of the module.
    if !n.isInternalDetail && !(`Cleap.Tests.Negation.Check).isPrefixOf n &&
        n.getRoot != `CleapLibraryModule then out := out.push n
  return out.qsort Name.lt

open Lean in
/-- C1: every axiom any declaration of the module depends on, and the declarations that depend
on one, with their axioms. -/
def axiomReport (mod : Name) : CoreM Unit := do
  let env ← getEnv
  let mut used : NameSet := {}
  let mut withAx : Array String := #[]
  for n in declsOf env mod do
    let axs ← collectAxioms n
    if !axs.isEmpty then
      withAx := withAx.push s!"{n.replacePrefix mod .anonymous}: {axs.qsort Name.lt}"
      for a in axs do used := used.insert a
  logInfo m!"{mod}: {(declsOf env mod).size} declarations; axioms {used.toArray.qsort Name.lt}\n{String.intercalate "\n" withAx.toList}"

open Lean in
/-- C4: a name that mentions fuel, search, probes or solvers, in any case. -/
def namedForProduction (n : Name) : Bool :=
  ["fuel", "search", "probe", "solver"].any fun w => (n.toString.toLower.splitOn w).length > 1

-- The check of C4 is not vacuous: it sees the four words in names of the runtime.
#guard namedForProduction `KicsLean.Refining.search_complete
#guard namedForProduction `KicsLean.LawfulProbe
#guard namedForProduction `KicsLean.RefSolver
#guard namedForProduction `KicsLean.Branch.Fuel
#guard !namedForProduction `KicsLean.Evidence.Sound

open Lean in
/-- C4: declarations of the module whose name, or a constant in whose statement, is named for
fuel, search, probes or solvers. -/
def vocabularyReport (mod : Name) : CoreM Unit := do
  let env ← getEnv
  let hit := namedForProduction
  let mut hits : Array Name := #[]
  for n in declsOf env mod do
    let some ci := env.find? n | continue
    if hit n || ci.type.getUsedConstants.any hit then hits := hits.push n
  logInfo m!"{mod}: {hits.size} statements about evidence production {hits.toList}"

end Check

open Check

/--
info: KicsLean.Negation: 95 declarations; axioms [propext]
KicsLean.EvidenceOn.mk.injEq: #[propext]
-/
#guard_msgs in #eval axiomReport `KicsLean.Negation

/--
info: Cleap.Tests.Negation: 86 declarations; axioms [propext, Quot.sound]
bird2_not_sound_all: #[propext]
coin: #[propext]
emptiness_without_completeness: #[propext]
even3_neg: #[propext]
even3_refuted_by_emptiness: #[propext, Quot.sound]
evenEv: #[propext]
evenEv_exact: #[propext]
evenEv_negComplete: #[propext]
evenEv_sound: #[propext]
evenRem: #[propext, Quot.sound]
evenRem_posComplete: #[propext, Quot.sound]
even_rem: #[propext, Quot.sound]
notEven_not_even: #[propext]
not_even3: #[propext]
ofPos_negComplete_all_iff: #[propext]
scope_pair: #[propext, Quot.sound]
split_even: #[propext]
split_needs_completeness: #[propext]
typeCodeOf_Γ0: #[propext]
σ0_admissible: #[propext]
-/
#guard_msgs in #eval axiomReport `Cleap.Tests.Negation

/-- info: KicsLean.Negation: 0 statements about evidence production [] -/
#guard_msgs in #eval vocabularyReport `KicsLean.Negation

/-- info: Cleap.Tests.Negation: 0 statements about evidence production [] -/
#guard_msgs in #eval vocabularyReport `Cleap.Tests.Negation

end Cleap.Tests.Negation
