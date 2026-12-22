import Cleap.Bridge.PairGenRules
import Cleap.Source.CaseRefine
library_module bridge

/-!
# Cleap.Bridge.A6Refine: a pairing about the refined term, carried back to the original (step A6)

doc/TASK-A6.md Z1, Z2. The generator predicts the target of a program whose case branch reads its
scrutinee from the refined term `refineAll e` (`Cleap.Source.CaseRefine`), and builds both halves
about that term. These lemmas are the one place where a claim goes back to the original term: both
halves speak only of what a term derives, and `refineAll_iff` says that the two derive the same.
-/

namespace Cleap.Bridge.A6Refine

open Cleap.Source (Ctx Ty Tm Env refineAll refineAll_iff)

/-- **Soundness, carried back** (Z2). -/
theorem Snd.of_refineAll {Γ : Ctx} {σ : KicsLean.Valuation} {ρ : Env Γ} {e : Tm Γ .nat}
    {t : KicsLean.N.L} (h : PairSound.Snd σ ρ (refineAll e) t) : PairSound.Snd σ ρ e t :=
  (refineAll_iff e _ _).mpr h

/-- **Completeness, carried back** (Z2). -/
theorem CmpF.of_refineAll {Γ : Ctx} {S : KicsLean.TypingCtx} {R : List (List Nat)}
    {τ : PairComplete.TEnv Γ} {e : Tm Γ .nat} {T : Nat → KicsLean.N.L}
    (h : PairCompleteF.CmpF S R τ (refineAll e) T) : PairCompleteF.CmpF S R τ e T :=
  fun hτ r ρ v hr hρ hd => h hτ r ρ v hr hρ ((refineAll_iff e _ _).mp hd)

end Cleap.Bridge.A6Refine
