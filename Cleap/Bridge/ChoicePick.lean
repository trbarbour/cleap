import Cleap.Bridge.DetBind
import KicsLean.Meaning
library_module bridge

/-!
# Cleap.Bridge.ChoicePick: the value of a shared binary choice, picked by one decision (step G10.1)

doc/TASK-G10.md Y1, Y2, Y5; Fable's ruling on G10 (2). A binding `let z := ea ? eb` whose two
alternatives are deterministic (`DetT ea fa`, `DetT eb fb`) consumes **one** root `p`, its decision
root. Its realisation is the value the decision at `p` picks (`pick σ p (fa ρ) (fb ρ)`): the left
alternative's value for the decision `0`, the right one's for `1`, and `⊥` while the root is
undecided. Every read of `z` reads this one value under one valuation, so the two fields of `(z, z)`
cannot come from different decisions.

* `Val.leB`: the information order as a Boolean (`leB_iff`), so that the realising root assignment
  can choose the decision from a value, constructively (no choice principle).
* `pick`, `pick_of_dec`: the value the decision picks; `derives_choice_pick`: the choice derives the
  picked value; `le_pick_of_derives`: every derived value is below the value one of the two decisions
  picks, and `decOf` is that decision.

Lean core, the source semantics and the meaning of a decision only.
-/

namespace Cleap.Bridge.ChoicePick

open Cleap.Source
open Cleap.Bridge.DetBind (DetT)
open KicsLean (Valuation)

/-- **The information order, decided.** -/
def leB : {a : Ty} → Val a → Val a → Bool
  | _, .bot, _ => true
  | _, .zero, .zero => true
  | _, .one, .one => true
  | _, .pair v₁ v₂, .pair w₁ w₂ => leB v₁ w₁ && leB v₂ w₂
  | _, .nzero, .nzero => true
  | _, .succ v, .succ w => leB v w
  | _, _, _ => false

theorem leB_of_le : {a : Ty} → {v w : Val a} → v ⊑ w → leB v w = true
  | _, _, _, .bot => by cases ‹Val _› <;> rfl
  | _, _, _, .zero => rfl
  | _, _, _, .one => rfl
  | _, _, _, .pair h₁ h₂ => by simp only [leB, leB_of_le h₁, leB_of_le h₂, Bool.and_self]
  | _, _, _, .nzero => rfl
  | _, _, _, .succ h => by simp only [leB, leB_of_le h]

theorem le_of_leB : {a : Ty} → (v w : Val a) → leB v w = true → v ⊑ w
  | _, .bot, _, _ => .bot
  | _, .zero, .zero, _ => .zero
  | _, .one, .one, _ => .one
  | _, .pair v₁ v₂, .pair w₁ w₂, h => by
    simp only [leB, Bool.and_eq_true] at h
    exact .pair (le_of_leB v₁ w₁ h.1) (le_of_leB v₂ w₂ h.2)
  | _, .nzero, .nzero, _ => .nzero
  | _, .succ v, .succ w, h => .succ (le_of_leB v w h)
  | _, .zero, .bot, h | _, .zero, .one, h | _, .one, .bot, h | _, .one, .zero, h
  | _, .pair _ _, .bot, h | _, .nzero, .bot, h | _, .nzero, .succ _, h
  | _, .succ _, .bot, h | _, .succ _, .nzero, h => by simp [leB] at h

theorem leB_iff {a : Ty} {v w : Val a} : leB v w = true ↔ v ⊑ w :=
  ⟨le_of_leB v w, leB_of_le⟩

/-- **The value a binary choice's decision at the root `p` picks** (Y2): the left value for `0`,
the right one for `1`, `⊥` otherwise (an undecided root, or a decision that fits no alternative). -/
def pick {a : Ty} (σ : Valuation) (p : List Nat) (u v : Val a) : Val a :=
  match KicsLean.choose σ (.prog p) [0, 0] with
  | some 0 => u
  | some 1 => v
  | _ => .bot

/-- With the decision `k < 2` at the root, `pick` is the `k`-th value. -/
theorem pick_of_dec {a : Ty} {σ : Valuation} {p : List Nat} {k : Nat} (hk : k < 2)
    (h : σ (.prog p) = .app k []) (u v : Val a) : pick σ p u v = if k = 0 then u else v := by
  have hch : KicsLean.choose σ (.prog p) [0, 0] = some k := by
    unfold KicsLean.choose; rw [h]
    match k, hk with
    | 0, _ => rfl
    | 1, _ => rfl
  unfold pick; rw [hch]
  match k, hk with
  | 0, _ => rfl
  | 1, _ => rfl

/-- `pick` reads only the decision at its root. -/
theorem pick_congr {a : Ty} {σ₁ σ₂ : Valuation} {p : List Nat} (h : σ₁ (.prog p) = σ₂ (.prog p))
    (u v : Val a) : pick σ₁ p u v = pick σ₂ p u v := by
  unfold pick KicsLean.choose; rw [h]

/-- `pick` is monotone in the two values. -/
theorem pick_mono {a : Ty} (σ : Valuation) (p : List Nat) {u u' v v' : Val a} (hu : u ⊑ u')
    (hv : v ⊑ v') : pick σ p u v ⊑ pick σ p u' v' := by
  unfold pick
  split
  · exact hu
  · exact hv
  · exact .bot

variable {Γ : Ctx} {a : Ty} {ea eb : Tm Γ a} {fa fb : Env Γ → Val a}

/-- **The choice derives the picked value** (under every valuation; `⊥` while undecided). -/
theorem derives_choice_pick (ha : DetT ea fa) (hb : DetT eb fb) (σ : Valuation) (p : List Nat)
    (ρ : Env Γ) : Derives ρ (.choice ea eb) (pick σ p (fa ρ) (fb ρ)) := by
  unfold pick
  split
  · exact .choiceL ((ha.derives ρ _).mpr (Le.refl _))
  · exact .choiceR ((hb.derives ρ _).mpr (Le.refl _))
  · exact .bot

/-- The decision that realises a derived value `w` of the choice: `0` when `w` is below the left
value, else `1`. -/
def decOf (w : Val a) (u : Val a) : Nat := if leB w u then 0 else 1

theorem decOf_lt (w u : Val a) : decOf w u < 2 := by
  unfold decOf; split <;> decide

/-- **Every derived value is below the value its decision picks** (`decOf`), at every valuation
holding that decision on the root and every environment above. -/
theorem le_pick_of_derives (ha : DetT ea fa) (hb : DetT eb fb) {ρ ρ' : Env Γ} (hl : Env.Le ρ ρ')
    {w : Val a} (d : Derives ρ (.choice ea eb) w) {σ : Valuation} {p : List Nat}
    (hσ : σ (.prog p) = .app (decOf w (fa ρ)) []) : w ⊑ pick σ p (fa ρ') (fb ρ') := by
  rw [pick_of_dec (decOf_lt w (fa ρ)) hσ]
  unfold decOf at hσ ⊢
  by_cases hw : leB w (fa ρ) = true
  · rw [if_pos hw, if_pos rfl]
    exact (le_of_leB _ _ hw).trans (ha.mono _ _ hl)
  · rw [if_neg hw, if_neg (by decide)]
    rcases Derives.choice_iff.mp d with da | db
    · exact absurd (leB_of_le ((ha.derives ρ w).mp da)) hw
    · exact ((hb.derives ρ w).mp db).trans (hb.mono _ _ hl)

end Cleap.Bridge.ChoicePick

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.ChoicePick.le_pick_of_derives' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.ChoicePick.le_pick_of_derives
/-- info: 'Cleap.Bridge.ChoicePick.derives_choice_pick' does not depend on any axioms -/
#guard_msgs in #print axioms Cleap.Bridge.ChoicePick.derives_choice_pick
