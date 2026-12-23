import Cleap.Bridge.PairUnifyGen
import KicsLean.ScopedRepair

/-!
# Cleap.Bridge.T6Joint: the joint relation of `t6` over both unknowns (step P1.4)

doc/TASK-P1.md X7, C5; V2's T6 (`Cleap/Bridge/PairUnifyGen.lean`). `t6` binds `x` and `y`,
asks `x =:= succ y` and `x ≤ 2`, and returns `y`. Its answers on `y` are `0` and `1`
(`t6_answers`); that projection forgets which `x` each answer solved.

* **The joint relation over two IDs** (`JointOn`): `(a, b)` when one coherent well-typed valuation
  gives the answer `b` and gives `x`'s ID the number `a`. `answersA` is its projection on `b`
  (`answersA_iff_joint`).
* **X7** (`t6_joint`): `t6`'s joint relation is exactly `(1, 0)` and `(2, 1)`, from the meaning
  of `t6` under any coherent valuation (`t6_semA`: `σ x = succ (σ y)`, `y ≤ 1`).
* **The pair-valued source** (`t6pS`, the reader's term of `t6` with its result widened to
  `(x, y)`): it observes exactly the same two pairs (`t6p_obs`), so the joint relation is paired
  with it (`t6_joint_paired`).
* **C5** (`t6M2`, `x + y = 2` and `y ≤ 1`, returning `y`): the same projection on `y`
  (`t6M2_answers`), the joint relation `(2, 0)`, `(1, 1)` (`t6M2_joint`), and so not paired with
  `t6`'s pair-valued source (`t6M2_unpaired`). Written with atoms rather than a match on `y`:
  it changes only the relation between `x` and `y`.

The pairing is stated on the joint relation of the reference term and the valuation, not on a
pair-valued program: `Prod.L` has no semantics (it is not connected, P1.3), so a target that
returns `(x, y)` (`SumToOpen.kxT`) is checked by search rows, not by a pairing theorem.
-/

namespace Cleap.Bridge.T6Joint

open KicsLean (Valuation Coherent ID GTerm)
open Cleap.Std (N)
open Cleap.Bridge.PairUnifyGen
open Cleap.Bridge.AtomPairedGen (s₀ hl)

/-- The ID of `x` (the first unknown) and of `y` (the second). -/
abbrev xId : ID := Cleap.Supply.idAt 0 s₀
abbrev yId : ID := Cleap.Supply.idAt 1 s₀

/-- `b &> t` under the joint meaning, for a condition without holes: `t`'s value exactly when
`b` gives `true`. -/
theorem ensure_value {σ : Valuation} {n : Nat} {b : KicsLean.Bool.L} {t : KicsLean.N.L}
    (hb : KicsLean.Bool.L.HoleFree b) {v : Nat} :
    KicsLean.N.L.semA σ (KicsLean.ensure.L n b t) = .value v ↔
      KicsLean.Bool.L.semA σ b = .value true ∧ KicsLean.N.L.semA σ t = .value v := by
  rw [KicsLean.ensureL_semA σ n t hb]
  cases KicsLean.Bool.L.semA σ b with
  | value c => cases c <;> simp
  | fail => simp
  | cut => simp

/-- The atom `Σ cᵢ xᵢ + k rel 0` gives `true` exactly when its operands' values satisfy it. -/
theorem atom_true {σ : Valuation} {s : KicsLean.Supply} {rel : KicsLean.LinRel}
    {ops : List (Int × KicsLean.N.L)} {k : Int} :
    KicsLean.Bool.L.semA σ (KicsLean.linAtom s rel ops k) = .value true ↔
      ∃ v, KicsLean.opsVal σ ops = some v ∧ KicsLean.LinAtom.relHolds rel (v + k) = true := by
  rw [KicsLean.linAtom_semA]; simp

/-- A hole's joint meaning is the decoding of its term. -/
theorem hole_value {σ : Valuation} {i : ID} {v : Nat} :
    KicsLean.N.L.semA σ (.hole i) = .value v ↔ KicsLean.N.L.decode (σ i) = some v := by
  show KicsLean.Sem.ofOption _ = _ ↔ _
  cases KicsLean.N.L.decode (σ i) <;> simp [KicsLean.Sem.ofOption]

/-- **`t6` under a coherent valuation**: it gives `b` exactly when `σ x = succ (σ y)`, `y`
decodes to `b`, and `b + 1 ≤ 2`. -/
theorem t6_semA {σ : Valuation} (hσ : Coherent σ) (n : Nat) (b : Nat) :
    KicsLean.N.L.semA σ (t6.L n s₀).toRef = .value b ↔
      σ xId = .app 1 [σ yId] ∧ KicsLean.N.L.decode (σ yId) = some b ∧ b ≤ 1 := by
  rw [t6_toRef, ensure_value (PairUnify.unify_holeFree _ _ _), ensure_value (KicsLean.linAtom_holeFree _ _ _ _),
    atom_true, hole_value,
    KicsLean.Bool.L.noAtom_semA σ (PairUnify.unify_noAtom _ .hole (.succ .hole)),
    KicsLean.N.L.unify_true_iff hσ]
  simp only [KicsLean.N.L.gsem, KicsLean.opsVal, KicsLean.N.L.semA]
  constructor
  · rintro ⟨⟨g, h1, h2⟩, ⟨v, hv, hr⟩, hy⟩
    have hx : σ xId = .app 1 [σ yId] := by
      have e1 : σ xId = g := KicsLean.Sem.value.inj h1
      have e2 : GTerm.app 1 [σ yId] = g := KicsLean.Sem.value.inj h2
      rw [e1, ← e2]
    have hdx : KicsLean.N.L.decode (σ xId) = some (b + 1) := by
      rw [hx]; show (KicsLean.N.L.decode (σ yId)).map (· + 1) = _; rw [hy]; rfl
    rw [hdx] at hv
    simp only [KicsLean.Sem.ofOption, Option.some.injEq] at hv
    subst hv
    simp only [KicsLean.LinAtom.relHolds, decide_eq_true_eq] at hr
    exact ⟨hx, hy, by omega⟩
  · rintro ⟨hx, hy, hb⟩
    have hdx : KicsLean.N.L.decode (σ xId) = some (b + 1) := by
      rw [hx]; show (KicsLean.N.L.decode (σ yId)).map (· + 1) = _; rw [hy]; rfl
    refine ⟨⟨.app 1 [σ yId], by rw [← hx], rfl⟩, ⟨1 * ((b + 1 : Nat) : Int) + 0, ?_, ?_⟩, hy⟩
    · rw [hdx]; rfl
    · simp only [KicsLean.LinAtom.relHolds, decide_eq_true_eq]; omega

/-! ## X7: the joint relation over both unknowns -/

/-- **The joint relation over two IDs**: `(a, b)` when some fuel and some coherent well-typed
valuation give the answer `b` and give the ID `i` the number `a`. `answersA` is its projection
on `b`. -/
def JointOn (S : KicsLean.TypingCtx) (P : KicsLean.Program KicsLean.N.L) (i : ID) (a b : Nat) : Prop :=
  ∃ n σ, Coherent σ ∧ KicsLean.WellTypedValuation S σ ∧ KicsLean.N.L.semA σ (P n s₀) = .value b ∧
    KicsLean.N.L.decode (σ i) = some a

theorem answersA_iff_joint {S : KicsLean.TypingCtx} {P : KicsLean.Program KicsLean.N.L} {i : ID} {b : Nat}
    (hi : ∀ σ, KicsLean.WellTypedValuation S σ → ∃ a, KicsLean.N.L.decode (σ i) = some a) :
    KicsLean.answersA S P b ↔ ∃ a, JointOn S P i a b := by
  constructor
  · rintro ⟨n, σ, hc, hw, h⟩
    obtain ⟨a, ha⟩ := hi σ hw
    exact ⟨a, n, σ, hc, hw, h, ha⟩
  · rintro ⟨_, n, σ, hc, hw, h, _⟩
    exact ⟨n, σ, hc, hw, h⟩

/-- A numeral as a tree. -/
def numG : Nat → GTerm
  | 0 => .app 0 []
  | k + 1 => .app 1 [numG k]

theorem numG_matches : ∀ k, KicsLean.matchesTypeCode .nat (numG k) = true
  | 0 => rfl
  | k + 1 => numG_matches k

theorem decode_numG : ∀ k, KicsLean.N.L.decode (numG k) = some k
  | 0 => rfl
  | k + 1 => by show (KicsLean.N.L.decode (numG k)).map (· + 1) = _; rw [decode_numG k]; rfl

/-- The valuation with `x = a` and `y = b` (everything else zero), coherent and well-typed for
any context of number roots. -/
def σxy (a b : Nat) : Valuation :=
  Valuation.ofRoots fun p => if p = [0] then numG a else if p = [1] then numG b else .app 0 []

theorem σxy_coherent (a b : Nat) : Coherent (σxy a b) := Valuation.ofRoots_coherent _

theorem σxy_wellTyped {S : KicsLean.TypingCtx}
    (hS : ∀ p s, S p = some (.data s) → s = .nat) (a b : Nat) :
    KicsLean.WellTypedValuation S (σxy a b) := by
  apply KicsLean.wellTyped_ofRootsT
  intro p s h
  rw [hS p s h]
  by_cases h0 : p = [0]
  · rw [ite_eq_left h0]; exact numG_matches a
  · rw [ite_eq_right h0]
    by_cases h1 : p = [1]
    · rw [ite_eq_left h1]; exact numG_matches b
    · rw [ite_eq_right h1]; rfl

theorem t6_ctx_nat : ∀ p s, t6.ctx p = some (.data s) → s = .nat := by
  intro p s h
  simp only [t6.ctx, t6.ctxR] at h
  repeat (first | (split at h) | (cases h; rfl) | cases h)

/-- **X7.** The joint relation of `t6` over `x` and its answer `y`: exactly `(1, 0)` and `(2, 1)`. -/
theorem t6_joint (a b : Nat) :
    JointOn t6.ctx (fun n s => (t6.L n s).toRef) xId a b ↔ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 1) := by
  constructor
  · rintro ⟨n, σ, hc, _, h, ha⟩
    obtain ⟨hx, hy, hb⟩ := (t6_semA hc n b).mp h
    rw [hx] at ha
    change (KicsLean.N.L.decode (σ yId)).map (· + 1) = _ at ha
    rw [hy] at ha
    simp only [Option.map_some, Option.some.injEq] at ha
    subst ha
    match b, hb with
    | 0, _ => exact .inl ⟨rfl, rfl⟩
    | 1, _ => exact .inr ⟨rfl, rfl⟩
  · intro h
    have ex : ∃ b', b = b' ∧ a = b' + 1 ∧ b' ≤ 1 := by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨0, rfl, rfl, by decide⟩
      · exact ⟨1, rfl, rfl, by decide⟩
    obtain ⟨b, rfl, rfl, hb⟩ := ex
    refine ⟨0, σxy (b + 1) b, σxy_coherent _ _, σxy_wellTyped t6_ctx_nat _ _, ?_, decode_numG _⟩
    exact (t6_semA (σxy_coherent _ _) 0 b).mpr ⟨rfl, decode_numG _, hb⟩

/-! ## The pair-valued source -/

section Source

open Cleap.Source (Obs Val Tm Total Derives Env Var Le Ty)

/-- `t6` returning both unknowns: `let x := free; let y := free; (x =:= succ y) &> (x ≤ 2) &> (x, y)`,
the reader's term of `t6` with its result widened to the pair. -/
def t6pS : Tm [] (.pair .nat .nat) :=
  .let_ .free (.let_ .free
    (.guard (.eq (.var (.there .here)) (.succ (.var .here)))
      (.guard (.atom .le [(Int.ofNat 1, .there .here)] (Int.negSucc 1))
        (.pair (.var (.there .here)) (.var .here)))))

/-- `t6pS` with its result projected on `y` is the reader's term of `t6`. -/
theorem t6pS_snd : (source% t6) = .let_ .free (.let_ .free
    (.guard (.eq (.var (.there .here)) (.succ (.var .here)))
      (.guard (.atom .le [(Int.ofNat 1, .there .here)] (Int.negSucc 1)) (.var .here)))) := rfl

/-- A pair of numerals. -/
abbrev P (a b : Nat) : Val (.pair .nat .nat) := .pair (Val.ofNat a) (Val.ofNat b)

/-- **The joint relation in the source**: exactly `(1, 0)` and `(2, 1)`. -/
theorem t6p_obs (v : Val (.pair .nat .nat)) : Obs t6pS v ↔ v = P 1 0 ∨ v = P 2 1 := by
  constructor
  · rintro ⟨ht, h⟩
    obtain ⟨u, -, h⟩ := Derives.let_iff.mp h
    obtain ⟨u', -, h⟩ := Derives.let_iff.mp h
    rcases Derives.guard_iff.mp h with e | ⟨hc, h⟩
    · subst e; cases ht
    rcases Derives.guard_iff.mp h with e | ⟨ha, hv⟩
    · subst e; cases ht
    rcases Derives.pair_iff.mp hv with rfl | ⟨v₁, v₂, rfl, h₁, h₂⟩
    · cases ht
    obtain ⟨t₁, t₂⟩ := Total.pair_iff.mp ht
    have e₁ : v₁ = u := t₁.le_eq (Derives.var_iff.mp h₁)
    have e₂ : v₂ = u' := t₂.le_eq (Derives.var_iff.mp h₂)
    subst e₁ e₂
    obtain ⟨b, rfl⟩ := t₂.exists_ofNat
    obtain ⟨w, hw, d₁, d₂⟩ := Derives.eq_one_iff.mp hc
    rcases Derives.succ_iff.mp d₂ with rfl | ⟨w', rfl, d₃⟩
    · cases hw
    have hw' : Total w' := by cases hw; assumption
    have e' : w' = Val.ofNat b := hw'.le_eq (Derives.var_iff.mp d₃)
    subst e'
    have hu : v₁ = Val.ofNat (b + 1) := (hw.le_eq (Derives.var_iff.mp d₁)).symm
    subst hu
    rcases Derives.atom_iff.mp ha with e | ⟨-, s, hs, hr⟩
    · cases e
    simp only [Cleap.Source.linVal, Env.get, PairSound.num?_ofNat] at hs
    cases hs
    simp only [Cleap.Source.Rel.test, decide_eq_true_eq] at hr
    have e1 : (Int.ofNat 1) = 1 := rfl
    rw [e1, Int.one_mul] at hr
    have hb : b = 0 ∨ b = 1 := by omega
    rcases hb with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  · have mk : ∀ b, b ≤ 1 → Obs t6pS (P (b + 1) b) := fun b hb => by
      refine ⟨.pair (Total.ofNat _) (Total.ofNat _), .let_ (u := Val.ofNat (b + 1)) .free
        (.let_ (u := Val.ofNat b) .free
          (.guard (.eq (w := Val.ofNat (b + 1)) (Total.ofNat _) (.var (Le.refl _))
            (.succ (.var (Le.refl _)))) (.guard ?_ (.pair (.var (Le.refl _)) (.var (Le.refl _))))))⟩
      refine Derives.atom_iff.mpr (.inr ⟨rfl, b + 1, ?_, ?_⟩)
      · simp only [Cleap.Source.linVal, Env.get, PairSound.num?_ofNat]
        have e1 : (Int.ofNat 1) = 1 := rfl
        rw [e1, Int.one_mul, Int.add_zero]; rfl
      · simp only [Cleap.Source.Rel.test, decide_eq_true_eq]; omega
    rintro (rfl | rfl)
    · exact mk 0 (by decide)
    · exact mk 1 (by decide)

/-- **X7, paired.** `t6`'s joint relation over `x` and `y` is the pair-valued source's. -/
theorem t6_joint_paired (a b : Nat) :
    JointOn t6.ctx (fun n s => (t6.L n s).toRef) xId a b ↔ Obs t6pS (P a b) := by
  rw [t6_joint, t6p_obs]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact .inl rfl
    · exact .inr rfl
  · rintro (h | h) <;> simp only [P, Val.pair.injEq] at h
    · exact .inl ⟨Cleap.Source.Val.ofNat_injective h.1, Cleap.Source.Val.ofNat_injective h.2⟩
    · exact .inr ⟨Cleap.Source.Val.ofNat_injective h.1, Cleap.Source.Val.ofNat_injective h.2⟩

end Source

/-! ## C5: the mutant `x = 2 − y` -/

/-- `x + y = 2` and `y ≤ 1`, returning `y`: the same two values of `y` as `t6`, with the other
`x` for each. -/
@[logic] def t6M2 : N := let x : N := free; let y : N := free; atom!(x + y = 2) &> atom!(y ≤ 1) &> y

theorem t6M2_toRef (n : Nat) : (t6M2.L n s₀).toRef =
    KicsLean.ensure.L n (KicsLean.linAtom (Cleap.Supply.site 2 s₀) .eq [(1, hl 0), (1, hl 1)] (-2))
      (KicsLean.ensure.L n (KicsLean.linAtom (Cleap.Supply.site 3 s₀) .le [(1, hl 1)] (-1)) (hl 1)) := by
  simp only [t6M2.L, Cleap.Tests.Milestone.toRef_hom.ensure_L, _root_.Bool.L.toRef_ofRef]
  rfl

/-- The mutant under any valuation: `b` exactly when `x` decodes to `a` with `a + b = 2`, `y`
decodes to `b`, and `b ≤ 1`. -/
theorem t6M2_semA (σ : Valuation) (n b : Nat) :
    KicsLean.N.L.semA σ (t6M2.L n s₀).toRef = .value b ↔
      ∃ a, KicsLean.N.L.decode (σ xId) = some a ∧ a + b = 2 ∧
        KicsLean.N.L.decode (σ yId) = some b ∧ b ≤ 1 := by
  rw [t6M2_toRef, ensure_value (KicsLean.linAtom_holeFree _ _ _ _),
    ensure_value (KicsLean.linAtom_holeFree _ _ _ _), atom_true, atom_true, hole_value]
  simp only [KicsLean.opsVal, KicsLean.N.L.semA]
  constructor
  · rintro ⟨⟨v, hv, hr⟩, ⟨w, hw, hr'⟩, hy⟩
    cases hx : KicsLean.N.L.decode (σ xId) with
    | none => rw [hx] at hv; simp [KicsLean.Sem.ofOption] at hv
    | some a =>
      rw [hx, hy] at hv; rw [hy] at hw
      simp only [KicsLean.Sem.ofOption, Option.some.injEq] at hv hw
      subst hv hw
      simp only [KicsLean.LinAtom.relHolds, decide_eq_true_eq] at hr hr'
      exact ⟨a, rfl, by omega, hy, by omega⟩
  · rintro ⟨a, hx, hab, hy, hb⟩
    refine ⟨⟨1 * (a : Int) + (1 * (b : Int) + 0), ?_, ?_⟩, ⟨1 * (b : Int) + 0, ?_, ?_⟩, hy⟩
    · rw [hx, hy]; rfl
    · simp only [KicsLean.LinAtom.relHolds, decide_eq_true_eq]; omega
    · rw [hy]; rfl
    · simp only [KicsLean.LinAtom.relHolds, decide_eq_true_eq]; omega

theorem t6M2_ctx_nat : ∀ p s, t6M2.ctx p = some (.data s) → s = .nat := by
  intro p s h
  simp only [t6M2.ctx, t6M2.ctxR] at h
  repeat (first | (split at h) | (cases h; rfl) | cases h)

/-- The mutant's joint relation: exactly `(2, 0)` and `(1, 1)`. -/
theorem t6M2_joint (a b : Nat) :
    JointOn t6M2.ctx (fun n s => (t6M2.L n s).toRef) xId a b ↔ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 1) := by
  constructor
  · rintro ⟨n, σ, _, _, h, ha⟩
    obtain ⟨a', hx, hab, _, hb⟩ := (t6M2_semA σ n b).mp h
    rw [hx] at ha; cases ha
    match b, hb, hab with
    | 0, _, hab => exact .inl ⟨by simpa using hab, rfl⟩
    | 1, _, hab => exact .inr ⟨by simpa using hab, rfl⟩
  · intro h
    have hab : a + b = 2 ∧ b ≤ 1 := by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, by decide⟩
    refine ⟨0, σxy a b, σxy_coherent _ _, σxy_wellTyped t6M2_ctx_nat _ _, ?_, decode_numG _⟩
    exact (t6M2_semA _ 0 b).mpr ⟨a, decode_numG _, hab.1, decode_numG _, hab.2⟩

/-- **C5, the projection.** The mutant answers the same values of `y` as `t6`: `0` and `1`. -/
theorem t6M2_answers (b : Nat) :
    KicsLean.answersA t6M2.ctx (fun n s => (t6M2.L n s).toRef) b ↔
      KicsLean.answersA t6.ctx (fun n s => (t6.L n s).toRef) b := by
  rw [t6_answers]
  constructor
  · rintro ⟨n, σ, _, _, h⟩
    obtain ⟨_, _, _, _, hb⟩ := (t6M2_semA σ n b).mp h
    exact hb
  · intro hb
    refine ⟨0, σxy (2 - b) b, σxy_coherent _ _, σxy_wellTyped t6M2_ctx_nat _ _, ?_⟩
    exact (t6M2_semA _ 0 b).mpr ⟨2 - b, decode_numG _, by omega, decode_numG _, hb⟩

/-- **C5.** The joint relations differ: the mutant has `(2, 0)`, which `t6` has not. -/
theorem t6M2_joint_ne : JointOn t6M2.ctx (fun n s => (t6M2.L n s).toRef) xId 2 0 ∧
    ¬ JointOn t6.ctx (fun n s => (t6.L n s).toRef) xId 2 0 :=
  ⟨(t6M2_joint 2 0).mpr (.inl ⟨rfl, rfl⟩), fun h => by
    rcases (t6_joint 2 0).mp h with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h⟩

open Cleap.Source (Obs) in
/-- **C5, unpaired.** The mutant's joint relation is not the pair-valued source of `t6`. -/
theorem t6M2_unpaired : ¬ ∀ a b,
    JointOn t6M2.ctx (fun n s => (t6M2.L n s).toRef) xId a b ↔ Obs t6pS (P a b) := fun h => by
  have h20 := (h 2 0).mp t6M2_joint_ne.1
  exact t6M2_joint_ne.2 ((t6_joint_paired 2 0).mpr h20)

/-! ## Axiom pins -/

/-- info: 'Cleap.Bridge.T6Joint.ensure_value' depends on axioms: [propext] -/
#guard_msgs in #print axioms ensure_value
/-- info: 'Cleap.Bridge.T6Joint.atom_true' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms atom_true
/-- info: 'Cleap.Bridge.T6Joint.hole_value' depends on axioms: [propext] -/
#guard_msgs in #print axioms hole_value
/-- info: 'Cleap.Bridge.T6Joint.t6_semA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms t6_semA
/-- info: 'Cleap.Bridge.T6Joint.answersA_iff_joint' does not depend on any axioms -/
#guard_msgs in #print axioms answersA_iff_joint
/-- info: 'Cleap.Bridge.T6Joint.t6_joint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms t6_joint
/-- info: 'Cleap.Bridge.T6Joint.t6p_obs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms t6p_obs
/-- info: 'Cleap.Bridge.T6Joint.t6_joint_paired' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms t6_joint_paired
/-- info: 'Cleap.Bridge.T6Joint.t6M2_semA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms t6M2_semA
/-- info: 'Cleap.Bridge.T6Joint.t6M2_joint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms t6M2_joint
/-- info: 'Cleap.Bridge.T6Joint.t6M2_answers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms t6M2_answers
/-- info: 'Cleap.Bridge.T6Joint.t6M2_joint_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms t6M2_joint_ne
/-- info: 'Cleap.Bridge.T6Joint.t6M2_unpaired' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms t6M2_unpaired

end Cleap.Bridge.T6Joint
