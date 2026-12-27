import Cleap.Bridge.REP76Agree
import Cleap.Bridge.REP115Local

/-!
# Cleap.Bridge.REP115Rules: rules for the agreement in the generator's order (step REP115, an experiment)

doc/TASK-LEAN-AFTER-1033.md, "REP115"; doc/reports/REPORT-REP115.md. Step REP76 proves with one rule for each construct that a
generated query follows its text, and numbers the draws in the order of the text. **Its rule for a match is the first that doesn't
fit a draw in a branch**: it gives the branch for `true` the first numbers.

`LateSim` is the same relation with the generator's order. **Three rules differ**: `test`, where the branch for `false` comes
first, and `or` and `eq`, where the operator comes after its operands. These two also allow draws below an operand, which REP76's
rules don't. `follows_of_sim` ends a proof. The rules are applied by hand here. No program does it, as `agreement%` does for
the order of the text.

**No command, rule or table reads this module, and the generator is unchanged.**
-/

namespace Cleap.REP115

open KicsLean Cleap.REP31 Cleap.REP35 Cleap.REP76
open Cleap.REP101 (LateFollows)

/-- The library's bits, as the generator uses them. -/
abbrev Own := _root_.Bool.L

/-- **The generated term `t` is the translation of the text `r` with the generator's labels** from `k` on, and `k'` is the next
free one. -/
def LateSim (n : Nat) (s : Supply) (t : Own) {Γ : Nat} (r : Raw Γ) (env : Fin Γ → Ref) (k k' : Nat) : Prop :=
  r.lateTrans (.at s) n env k = (t.toRef, k')

namespace LateSim

variable {n : Nat} {s : Supply} {Γ : Nat} {env : Fin Γ → Ref} {k k₁ k₂ k₃ : Nat}

theorem lit (b : Bool) : LateSim n s (bif b then .true else .false) (.lit b) env k k := by cases b <;> rfl
theorem var (x : Fin Γ) (t : Own) (h : env x = t.toRef) : LateSim n s t (.var x) env k k := congrArg (·, k) h
theorem free (k : Nat) : LateSim n s (NonDet.hole (Supply.idAt k s)) .free env k (k + 1) := rfl

/-- The program may use the bound term in place, so the rule names no function of it. -/
theorem bind {e t : Own} {re : Raw Γ} {rb : Raw (Γ + 1)} (he : LateSim n s e re env k k₁)
    (hb : LateSim n s t rb (push e.toRef env) k₁ k₂) : LateSim n s t (.bind re rb) env k k₂ := by
  unfold LateSim at *
  simp only [Raw.lateTrans, he]; exact hb

/-- **The branch for `false` has the first labels.** -/
theorem test {M : Match} (hM : IsTest M) {e : Own} {t f : Unit → Own} {re rt rf : Raw Γ} (he : LateSim n s e re env k k₁)
    (hf : LateSim n s (f ()) rf env k₁ k₂) (ht : LateSim n s (t ()) rt env k₂ k₃) :
    LateSim n s (M n f t e) (.test re rt rf) env k k₃ := by
  unfold LateSim at *
  simp only [Raw.lateTrans, he, ht, hf, hM n f t e]

/-- The operator's label comes last. -/
theorem or {a b : Own} {ra rb : Raw Γ} (ha : LateSim n s a ra env k k₁) (hb : LateSim n s b rb env k₁ k₂) :
    LateSim n s (choice2 (Supply.idAt k₂ s) (fun _ => a) fun _ => b) (.or ra rb) env k (k₂ + 1) := by
  unfold LateSim at *
  simp only [Raw.lateTrans, ha, hb]
  refine Prod.ext (congrArg (KicsLean.Bool.L.choice _ _) (funext fun
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl)) rfl

/-- The same for an equality. -/
theorem eq {a b : Own} {ra rb : Raw Γ} (ha : LateSim n s a ra env k k₁) (hb : LateSim n s b rb env k₁ k₂) :
    LateSim n s (_root_.Bool.L.ofRef (unify (Supply.site k₂ s) a b)) (.eq ra rb) env k (k₂ + 1) := by
  unfold LateSim at *
  simp only [Raw.lateTrans, ha, hb, _root_.Bool.L.toRef_ofRef]; rfl

theorem post {a b : Own} {ra rb : Raw Γ} (ha : LateSim n s a ra env k k₁) (hb : LateSim n s b rb env k₁ k₂) :
    LateSim n s (ensure.L n a.toRef b) (.post ra rb) env k k₂ := by
  unfold LateSim at *
  simp only [Raw.lateTrans, ha, hb, ensure_ref]

end LateSim

/-- **A proof along the rules is a proof of agreement.** -/
theorem follows_of_sim {q : Program Own} {o : Option (Raw 0)} {r : Raw 0} (ho : o = some r) {k : Nat}
    (h : ∀ (n : Nat) (s : Supply), LateSim n s (q n s) r.given nobody 0 k) : LateFollows q o :=
  ⟨r, ho, fun n s => (congrArg Prod.fst (h n s)).symm⟩

end Cleap.REP115
