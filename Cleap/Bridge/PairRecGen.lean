import Cleap.Bridge.PairRecRules
import Cleap.Bridge.AtomPairedGen
import Cleap.Bridge.V2Regressions

/-!
# Cleap.Bridge.PairRecGen: a recursive query paired from the rules (step V2.2, V3, V4)

doc/TASK-V2.md. A generated structural recursion on a number (`f.G`, `f.L`) reaches the
reference recursion `PairRec.recL` through `toRef`, given its defining equations, each by `rfl`
(`IsRecG`, `IsRecL`, as `IsCaseG`/`IsCaseL` do for matchers in step N4).

* `add_toRef`: `Constraints.add` is `recL` with the second argument as the zero branch.
* `mixG_toRef`: T2's `mixG` is `recL` whose step calls `add` at the same fuel.
* **`mixQ_paired`** (V4 on T2's query, Fable's choice; `sumTo` waits for V2.3, because its
  source uses `=:=` on a compound term): the joint pairing of `mixG (one ? two)` with the
  source `mixT`, built only from the per-former rules (`Snd.recNat`, `CmpF.recNat`) and
  `paired_ofF`. Its answers are exactly 1 and 3 (`mix_obs`), so the two mixed histories of T2
  are excluded by the rules, not by computation.
-/

namespace Cleap.Bridge.PairRecGen

open Cleap.Source (Obs Val Tm Total Derives Env Var Le)
open KicsLean (Valuation Coherent ID)
open Cleap.Tests (N)
open Cleap.Tests.AtomSurface
open PVal PairSound PairComplete PairCompleteF PairRec
open Cleap.Bridge.AtomPairedGen (toRef_choice2 s₀)
open Cleap.Bridge.V2Regressions

-- The generic transport (`IsRecG`, `IsRecL`) and `addR` with its rules:
-- `Cleap.Bridge.PairRecRules` (step E3.2).

/-! ## `mixG` -/

/-- The reference step of `mixG`: the successor of `add` at the same level. -/
def mixSt (n : Nat) (p q : KicsLean.N.L) : KicsLean.N.L := .succ (addR n p q)

theorem mixG_rec : IsRecG mixG.G (fun _ => .zero)
    (fun n p q => .succ (Cleap.Tests.Constraints.add.L n p q)) :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ _ _ => rfl, fun _ _ => rfl⟩

theorem mixG_recL : IsRecL mixG.L mixG.G := ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem mixG_toRef (n : Nat) (x : N.L) :
    (mixG.L n x).toRef = recL (fun _ => .zero) mixSt n x.toRef :=
  mixG_recL.toRef mixG_rec (fun _ => rfl)
    (fun n p q => by
      show KicsLean.N.L.succ (Cleap.Tests.Constraints.add.L n p q).toRef = _
      rw [add_toRef]; rfl) n x

/-! ## Monotonicity of the step -/

theorem mixSt_mono : StepMono mixSt := fun {_ _} p {_ _} hnm hq => .succ (addR_mono hnm p hq)

/-! ## The source step against the reference step -/

variable {Γ : Cleap.Source.Ctx} {S : KicsLean.TypingCtx} {R : List (List Nat)}

/-- The source step against `mixSt`. -/
theorem step_cmpF {τ : TEnv Γ} (p q : KicsLean.N.L) :
    CmpF S R (.cons q (.cons p τ)) stepT fun n => mixSt n p q :=
  CmpF.succ (add_cmpF p q)

/-! ## V4 on T2: `mixG (one ? two)` paired from the rules -/

/-- The scrutinee: the choice at root `[0]` between one and two. -/
abbrev mixS : KicsLean.N.L :=
  Cleap.choice2 (.prog [0]) (fun _ => .succ .zero) fun _ => .succ (.succ .zero)

theorem mixQ_toRef (n : Nat) : (mixQ.L n s₀).toRef = recL (fun _ => .zero) mixSt n mixS := by
  simp only [mixQ.L, mixG_toRef, toRef_choice2]; rfl

theorem mixS_supp : Supp [[0]] mixS :=
  .choice (by decide) fun
    | 0 => .succ .zero
    | 1 => .succ (.succ .zero)
    | _ + 2 => .fail

/-- **V4, soundness half**, from `Snd.recNat`. -/
theorem mixQ_snd (n : Nat) (σ : Valuation) (hσ : Coherent σ) :
    Snd σ .nil mixT (mixQ.L n s₀).toRef := by
  rw [mixQ_toRef]
  exact Snd.recNat hσ n (Snd.choice (Snd.succ Snd.nzero) (Snd.succ (Snd.succ Snd.nzero)))
    (fun _ => Snd.nzero) (fun n p q => Snd.succ (add_snd hσ n p q))

/-- **V4, completeness half**, from `CmpF.recNat`, with the fuel chosen per derivation. -/
theorem mixQ_cmpF : CmpF mixQ.ctx [] .nil mixT fun n => (mixQ.L n s₀).toRef := by
  have e : (fun n => (mixQ.L n s₀).toRef) = fun n => recL (fun _ => .zero) mixSt n mixS :=
    funext mixQ_toRef
  rw [e]
  exact CmpF.recNat [[0]]
    (Cmp.choice (c := [0]) rfl (by decide) (Cmp.succ Cmp.nzero) (Cmp.succ (Cmp.succ Cmp.nzero)))
    (fun _ => mixS_supp) (Cmp.toF (T := fun _ => .zero) (n := 0) Cmp.nzero)
    (fun _ => KicsLean.N.L.Approx.refl _) (fun _ _ => .zero) step_cmpF
    (fun _ n _ _ hp hq => .succ (Supp.addR n hp hq)) mixSt_mono

/-- **V4 on T2: the joint pairing of `mixQ`, from the rules.** The generated recursion answers
exactly what the source recursion observes: 1 and 3, never a mixed history. -/
theorem mixQ_paired : AtomPaired.SourceLevelA mixQ.ctx mixT AtomPaired.encNat
    fun n s => (mixQ.L n s).toRef :=
  paired_ofF (fun n σ hσ => mixQ_snd n σ hσ) mixQ_cmpF (by natOnly_tac mixQ.ctx mixQ.ctxR)

/-! ## V7: a recursive mutant -/

/-- A step that reuses the recursive result of another branch: the recursion's result comes
from an independent copy of the scrutinee's choice. -/
@[logic] def mixGM : N → N → N
  | .zero, _ => .zero
  | .succ p, .zero => .succ p
  | .succ p, .succ q => .succ (Cleap.Tests.Constraints.add p (mixG q))

/-- `mixQ` with the scrutinee's choice duplicated, one copy for the predecessor and one for the
recursive result. -/
@[logic] def mixQM : N :=
  mixGM (N.succ N.zero <|> N.succ (N.succ N.zero)) (N.succ N.zero <|> N.succ (N.succ N.zero))

/-- The mixed history: predecessor 0 (from one), recursive result `mixG 1 = 1` (from two),
answer 2. -/
theorem mixQM_answers_two :
    KicsLean.answersA mixQM.ctx (fun n s => (mixQM.L n s).toRef) 2 :=
  ⟨6, val (upd (fun _ => gn 0) [1] (.app 1 [])), AtomPaired.coherent_val _,
    wellTyped_val ((rootsOK_zero (by natOnly_tac mixQM.ctx mixQM.ctxR)).upd_branch rfl _),
    by decide +kernel⟩

/-- **V7.** The mutant does not pair with T2's source: it answers the mixed value 2. -/
theorem mixQM_unpaired : ¬ AtomPaired.SourceLevelA mixQM.ctx mixT AtomPaired.encNat
    fun n s => (mixQM.L n s).toRef := fun h =>
  mix_unmixed (by rw [← encNat_eq]; exact (h 2).mpr mixQM_answers_two)

/-! ## Pins -/

/-- info: 'Cleap.Bridge.PairRecGen.mixG_toRef' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms mixG_toRef
/-- info: 'Cleap.Bridge.PairRecGen.mixQ_paired' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mixQ_paired
/-- info: 'Cleap.Bridge.PairRecGen.mixQM_unpaired' depends on axioms: [propext] -/
#guard_msgs in #print axioms mixQM_unpaired

end Cleap.Bridge.PairRecGen
