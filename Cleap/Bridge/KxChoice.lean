import Cleap.Bridge.SumToOpen
import Cleap.Bridge.LetFuelCall

/-!
# Cleap.Bridge.KxChoice: the `(k, x)` query observed through its choice (step V3.4)

doc/TASK-V3.md, Y6, G6, G7, R5. `kx = let k := 1 ? 2; (k, sumTo k)` returns the target it solved
with the answer. Step P1 left the pair-valued pairing out; this module observes the call
`sumTo (1 ? 2)` **jointly with its argument**, through the shared target expression for `k`:

* `Joint S kt P a b`: some fuel and some coherent, well-typed valuation `σ` give the argument's
  target `kt` the value `a` and the call's run the value `b`, under **one** `σ`.
* **`joint_iff`**: for any choice whose source and target pair (`Snd`, `Cmp`), the joint relation
  of the call is the observation of `let k := choice; (k, sumToOpen)`. Soundness under one `σ`
  (`Snd.let_`, then `Derives.pair`); completeness by the choice's `Cmp`, then `sumTo`'s open
  `CmpF` under the bindings, whose final root assignment keeps the choice's root (`AgreeOn`), so
  `kt` keeps its value.
* **G6, `kx_joint`**: exactly the five pairs `(1, 0), (1, 1), (2, 0), (2, 1), (2, 2)`.
* **G7, `kxSw_joint`**: the call with its alternatives exchanged, `sumTo (2 ? 1)`, has the same
  joint relation.
* **R5, `branch_reading_changes`**: a relation that reads the choice's branch number as the value
  does change under the exchange: branch `0` with result `2` is a run of the exchanged call and
  not of the original. The ID of a choice selects an alternative; the value is the alternative's
  payload (`pval`), read under the same valuation as the result (Y6).

No claim is made about a pair-valued result (Y6): the pair here is assembled from two number
observations under one valuation.
-/

namespace Cleap.Bridge.KxChoice

open Cleap.Source (Obs Val Tm Total Derives Env Var Le)
open KicsLean (Valuation Coherent ID GTerm)
open Cleap.Std (N)
open Cleap.Std (val)
open KicsLean (num)
open PVal PairSound PairComplete PairCompleteF PairUnify PairRec PairRecGen
open Cleap.Bridge.AtomPairedGen (s₀)
open Cleap.Bridge.SumChoice (kT kT_supp kT_noAtom kT_natHoles)
open Cleap.Bridge.SumToOpen (sumToOpen sumToR kS kxS P sumTo_open_snd sumTo_open_cmpF
  sumToCall_toRef kx_obs_five)
open KicsLean.N.L (NoAtom)
open Cleap.Source.Unknowns (var_self)

/-! ## The joint relation -/

/-- **The joint relation of the argument and the call**: under one coherent, well-typed
valuation, the argument's target has value `a` and the run at some fuel has value `b`. -/
def Joint (S : KicsLean.TypingCtx) (kt : KicsLean.N.L) (Q : KicsLean.Program KicsLean.N.L)
    (a b : Nat) : Prop :=
  ∃ (n : Nat) (σ : Valuation), Coherent σ ∧ KicsLean.WellTypedValuation S σ ∧
    pval σ kt = Val.ofNat a ∧ pval σ (Q n KicsLean.Supply.root) = Val.ofNat b

/-- The pair query over a choice of targets. -/
def kxOf (ks : Tm [] .nat) : Tm [] (.pair .nat .nat) := .let_ ks (.pair (.var .here) sumToOpen)

theorem kxOf_kS : kxOf kS = kxS := rfl

/-- **The joint relation is the source's pair observation**, for any choice of targets whose
source and target pair. -/
theorem joint_iff {S : KicsLean.TypingCtx} {ks : Tm [] .nat} {kt : KicsLean.N.L}
    {Q : KicsLean.Program KicsLean.N.L} (hP : ∀ n, Q n KicsLean.Supply.root = sumToR n [1] kt)
    (hsnd : ∀ σ, Coherent σ → Snd σ .nil ks kt) (hcmp : Cmp S [] .nil ks kt)
    (hsupp : Supp [[0]] kt) (hna : NoAtom kt) (hdec : ∀ σ, DecOK σ kt) (hS : NatOnly S)
    (hS₀ : S [0, 1] = some (.data .nat)) (hS₁ : S [1, 1] = some (.data .nat)) (a b : Nat) :
    Joint S kt Q a b ↔ Obs (kxOf ks) (P a b) := by
  constructor
  · rintro ⟨n, σ, hσ, -, ha, hb⟩
    have h₁ : Derives .nil ks (Val.ofNat a) := by rw [← ha]; exact hsnd σ hσ
    have h₂ : Derives (.cons (Val.ofNat a) .nil) sumToOpen (Val.ofNat b) := by
      have h := sumTo_open_snd hσ n [1] hna (hdec σ)
      rw [ha, ← hP] at h
      have h' : Derives _ sumToOpen (pval σ (Q n KicsLean.Supply.root)) := h
      rw [hb] at h'; exact h'
    exact ⟨.pair (Total.ofNat _) (Total.ofNat _),
      .let_ (u := Val.ofNat a) h₁ (.pair (var_self _) h₂)⟩
  · rintro ⟨-, h⟩
    obtain ⟨u, hu, hb⟩ := Derives.let_iff.mp h
    rcases Derives.pair_iff.mp hb with he | ⟨v₁, v₂, he, h₁, h₂⟩
    · cases he
    simp only [P, Val.pair.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have eu : Val.ofNat a = u := (Total.ofNat a).le_eq (Derives.var_iff.mp h₁)
    subst eu
    obtain ⟨r₁, hr₁, -, hle₁⟩ := hcmp trivial (fun _ => num 0) .nil _ (rootsOK_zero hS)
      (fun _ x => nomatch x) hu
    obtain ⟨n, r₂, hr₂, ha₂, hle₂⟩ := sumTo_open_cmpF (R := [[0]]) [1] hS₀ hS₁ (by decide)
      (by decide) hna ⟨hsupp, trivial⟩ r₁ _ _ hr₁ (Env.Le.cons hle₁ (fun _ x => nomatch x)) h₂
    refine ⟨n, val r₂, AtomPaired.coherent_val r₂, wellTyped_val hr₂, ?_, ?_⟩
    · rw [← pval_agree ha₂ hsupp]; exact ((Total.ofNat a).le_eq hle₁).symm
    · rw [hP]; exact ((Total.ofNat b).le_eq hle₂).symm

theorem P_eq {a b c d : Nat} : P a b = P c d ↔ a = c ∧ b = d := by
  simp only [P, Val.pair.injEq]
  constructor
  · rintro ⟨h₁, h₂⟩; exact ⟨Cleap.Source.Val.ofNat_injective h₁, Cleap.Source.Val.ofNat_injective h₂⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩

/-- The five pairs. -/
def Five (a b : Nat) : Prop :=
  (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨ (a = 2 ∧ b = 0) ∨ (a = 2 ∧ b = 1) ∨ (a = 2 ∧ b = 2)

theorem kx_five (a b : Nat) : Obs kxS (P a b) ↔ Five a b := by
  rw [kx_obs_five]; simp only [P_eq, Five]

/-! ## G6: the call observed through its choice -/

theorem sumToCall_ctx_natOnly : NatOnly SumToOpen.sumToCall.ctx := by
  intro p s h
  simp only [SumToOpen.sumToCall.ctx, SumToOpen.sumToCall.ctxR, Cleap.Tests.SumTo.sumTo.ctxR] at h
  repeat' split at h
  all_goals first | (cases h; rfl) | cases h

/-- **G6.** Under one valuation, the argument's target and the call's run take exactly the five
pairs of `kx`. -/
theorem kx_joint (a b : Nat) :
    Joint SumToOpen.sumToCall.ctx kT (fun n s => (SumToOpen.sumToCall.L n s).toRef) a b ↔ Five a b := by
  rw [joint_iff (ks := kS) (fun n => sumToCall_toRef n)
    (fun _ _ => Snd.choice (Snd.succ Snd.nzero) (Snd.succ (Snd.succ Snd.nzero)))
    (Cmp.choice (c := [0]) rfl (by decide) (Cmp.succ Cmp.nzero) (Cmp.succ (Cmp.succ Cmp.nzero)))
    kT_supp kT_noAtom (fun σ => (kT_natHoles σ).decOK) sumToCall_ctx_natOnly rfl rfl a b,
    kxOf_kS, kx_five]

/-! ## G7: the alternatives exchanged -/

/-- `sumTo (2 ? 1)`. -/
@[logic] def sumToCallSw : N :=
  Cleap.Tests.SumTo.sumTo (N.succ (N.succ N.zero) <|> N.succ N.zero)

def kSw : Tm [] .nat := .choice (.succ (.succ .nzero)) (.succ .nzero)

abbrev kTw : KicsLean.N.L :=
  Cleap.choice2 (.prog [0]) (fun _ => .succ (.succ .zero)) fun _ => .succ .zero

theorem kTw_noAtom : NoAtom kTw :=
  .choice fun
    | 0 => .succ (.succ .zero)
    | 1 => .succ .zero
    | _ + 2 => .fail

theorem kTw_natHoles (σ : Valuation) : NatHoles σ kTw :=
  .choice fun
    | 0 => .succ (.succ .zero)
    | 1 => .succ .zero
    | _ + 2 => .fail

theorem kTw_supp : Supp [[0]] kTw :=
  .choice (by decide) fun
    | 0 => .succ (.succ .zero)
    | 1 => .succ .zero
    | _ + 2 => .fail

theorem sumToCallSw_toRef (n : Nat) : (sumToCallSw.L n s₀).toRef = sumToR n [1] kTw := by
  simp only [sumToCallSw.L, SumToOpen.sumTo_toRef, Cleap.Bridge.AtomPairedGen.toRef_choice2]
  rfl

theorem sumToCallSw_ctx_natOnly : NatOnly sumToCallSw.ctx := by
  intro p s h
  simp only [sumToCallSw.ctx, sumToCallSw.ctxR, Cleap.Tests.SumTo.sumTo.ctxR] at h
  repeat' split at h
  all_goals first | (cases h; rfl) | cases h

/-- A choice observes what its exchange observes. -/
theorem choice_comm {Γ : Cleap.Source.Ctx} {ρ : Env Γ} {e₁ e₂ : Tm Γ .nat} {u : Val .nat} :
    Derives ρ (.choice e₁ e₂) u ↔ Derives ρ (.choice e₂ e₁) u := by
  constructor <;> intro h <;> rcases Derives.choice_iff.mp h with h | h
  · exact .choiceR h
  · exact .choiceL h
  · exact .choiceR h
  · exact .choiceL h

theorem kxSw_obs (v : Val (.pair .nat .nat)) : Obs (kxOf kSw) v ↔ Obs kxS v := by
  constructor <;> rintro ⟨ht, h⟩ <;> refine ⟨ht, ?_⟩ <;> obtain ⟨u, hu, hb⟩ := Derives.let_iff.mp h
  · exact .let_ (choice_comm.mp hu) hb
  · exact .let_ (choice_comm.mp hu) hb

/-- **G7.** Exchanging the alternatives leaves the joint relation unchanged. -/
theorem kxSw_joint (a b : Nat) :
    Joint sumToCallSw.ctx kTw (fun n s => (sumToCallSw.L n s).toRef) a b ↔ Five a b := by
  rw [joint_iff (ks := kSw) (fun n => sumToCallSw_toRef n)
    (fun _ _ => Snd.choice (Snd.succ (Snd.succ Snd.nzero)) (Snd.succ Snd.nzero))
    (Cmp.choice (c := [0]) rfl (by decide) (Cmp.succ (Cmp.succ Cmp.nzero)) (Cmp.succ Cmp.nzero))
    kTw_supp kTw_noAtom (fun σ => (kTw_natHoles σ).decOK) sumToCallSw_ctx_natOnly rfl rfl a b,
    kxSw_obs, kx_five]

theorem kx_joint_swap (a b : Nat) :
    Joint sumToCallSw.ctx kTw (fun n s => (sumToCallSw.L n s).toRef) a b ↔
      Joint SumToOpen.sumToCall.ctx kT (fun n s => (SumToOpen.sumToCall.L n s).toRef) a b := by
  rw [kxSw_joint, kx_joint]

/-! ## R5: reading the branch number as the value -/

/-- **The branch reading**: the choice's root takes branch `c` and the run has value `b`. -/
def BranchJoint (S : KicsLean.TypingCtx) (Q : KicsLean.Program KicsLean.N.L) (c b : Nat) : Prop :=
  ∃ (n : Nat) (σ : Valuation), Coherent σ ∧ KicsLean.WellTypedValuation S σ ∧
    σ (.prog [0]) = .app c [] ∧ pval σ (Q n KicsLean.Supply.root) = Val.ofNat b

/-- The valuation with `k`'s branch `0`, `x = 2`, `y = 0`. -/
def r₂₀ : List Nat → GTerm := upd (upd (fun _ => num 0) [0, 1] (num 2)) [1, 1] (num 0)

/-- In the exchanged call branch `0` is `k = 2`, so `x = 2` is an answer. -/
theorem sw_branch_zero_two :
    BranchJoint sumToCallSw.ctx (fun n s => (sumToCallSw.L n s).toRef) 0 2 :=
  ⟨4, val r₂₀, AtomPaired.coherent_val _,
    wellTyped_val (((rootsOK_zero sumToCallSw_ctx_natOnly).upd_data rfl 2).upd_data rfl 0),
    rfl, by show pval _ (sumToCallSw.L 4 s₀).toRef = _; rw [sumToCallSw_toRef]; decide +kernel⟩

/-- In the original call branch `0` is `k = 1`, so `x = 2` is never an answer. -/
theorem orig_no_branch_zero_two :
    ¬ BranchJoint SumToOpen.sumToCall.ctx (fun n s => (SumToOpen.sumToCall.L n s).toRef) 0 2 := by
  rintro ⟨n, σ, hσ, hw, hc, hb⟩
  have hk : pval σ kT = Val.ofNat 1 :=
    (pval_choice_some σ _ (choose_app (k := 0) (by decide) hc)).trans rfl
  have h := (kx_joint 1 2).mp ⟨n, σ, hσ, hw, hk, hb⟩
  simp only [Five] at h
  omega

/-- **R5.** The joint relation through the payload is unchanged by the exchange (G7); the
relation that reads the branch number as the value changes. -/
theorem branch_reading_changes :
    BranchJoint sumToCallSw.ctx (fun n s => (sumToCallSw.L n s).toRef) 0 2 ∧
      ¬ BranchJoint SumToOpen.sumToCall.ctx (fun n s => (SumToOpen.sumToCall.L n s).toRef) 0 2 :=
  ⟨sw_branch_zero_two, orig_no_branch_zero_two⟩

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Bridge.KxChoice.kx_joint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms kx_joint

/-- info: 'Cleap.Bridge.KxChoice.kxSw_joint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms kxSw_joint

/-- info: 'Cleap.Bridge.KxChoice.branch_reading_changes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms branch_reading_changes

end Cleap.Bridge.KxChoice
