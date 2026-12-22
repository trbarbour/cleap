import Cleap.Bridge.A7Rules
import Cleap.Bridge.GraphRead
import Cleap.Source.Renaming
library_module bridge

/-!
# Cleap.Bridge.A8Unused: a binding that nothing reads (step A8)

doc/TASK-A8.md, Z2 and H1. In the source an unread binding is invisible, whatever it binds
(`Cleap.Source.Derives.let_unused_iff`; `let_unneeded_iff` here, decided from the term), and it needs no
value. The readable graph quantifies over total values, and there `∃ y, P` with `P` not reading `y` is
`P` only when the type has one: `exists_unused` takes it.

* `Snd.letUnread`: soundness of a `let` whose bound term is dropped. Completeness is
  `CmpF.letDrop`, `Cmp.letDrop` at `A7Rules.Demandless.of_unneeded`.
* **H1.** `sread_unused_nat`, `sread_unused_pair`: the graph of a body with an unread private unknown is
  that of the body, the unknown at any value.
-/

namespace Cleap.Bridge.A8Unused

open Cleap.Source (Val Tm Derives Env Ctx Ty)
open KicsLean (Valuation)
open PVal PairSound A7Rules

variable {Γ : Ctx}

/-- **An unread binding is invisible in the source** (Z2), decided from the term: whatever is bound, the
body derives what it derives with the variable undefined. -/
theorem let_unneeded_iff {a b : Ty} {ρ : Env Γ} {e₁ : Tm Γ b} {e₂ : Tm (b :: Γ) a} {v : Val a}
    (h : needs e₂ 0 = false) : Derives ρ (.let_ e₁ e₂) v ↔ Derives (.cons .bot ρ) e₂ v := by
  rw [Derives.let_iff]
  refine ⟨fun ⟨u, _, d⟩ => derives_unneeded e₂ h ?_ d, fun d => ⟨.bot, .bot, d⟩⟩
  intro a x hx
  cases x with
  | here => exact absurd rfl hx
  | there x => rfl

/-- **Soundness of a `let` whose bound term nothing reads**: the bound term is dropped. The variable is
undefined on both sides, as in `A7Rules.Snd.caseSkip`. -/
theorem Snd.letUnread {σ : Valuation} {ρ : Env Γ} {e₁ : Tm Γ .nat} {e₂ : Tm (.nat :: Γ) .nat}
    {t₂ : KicsLean.N.L} (h₂ : Snd σ (.cons (pval σ .cut) ρ) e₂ t₂) : Snd σ ρ (.let_ e₁ e₂) t₂ :=
  Snd.let_ (t₁ := .cut) Derives.bot h₂

/-- **A quantifier over a type with a value, for a variable nothing reads.** The value is an argument:
over a type without one the left side is false. -/
theorem exists_unused {α : Sort _} {P : Prop} (a : α) : (∃ _ : α, P) ↔ P :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨a, h⟩⟩

/-- The same for two variables, the components of an unread pair. -/
theorem exists_unused_pair {α β : Sort _} {P : Prop} (a : α) (b : β) : (∃ (_ : α) (_ : β), P) ↔ P :=
  (exists_congr fun _ => exists_unused b).trans (exists_unused a)

open GraphRead (PEnv PD SRead sread_free_nat sread_free_pair)

/-- The body at an unread variable's value is the body at any other. -/
theorem sread_unread {a b : Ty} {t : Tm (b :: Γ) a} (h : needs t 0 = false) (δ : PEnv Γ)
    (d d' : PD b) (v : Val a) : SRead t (.cons d δ) v ↔ SRead t (.cons d' δ) v := by
  have go : ∀ d d' : PD b, SRead t (.cons d δ) v → SRead t (.cons d' δ) v := fun d d' ⟨hv, k⟩ =>
    ⟨hv, derives_unneeded t h (fun a x hx => by
      cases x with
      | here => exact absurd rfl hx
      | there x => rfl) k⟩
  exact ⟨go d d', go d' d⟩

/-- **H1, a number.** The graph of a body with an unread private unknown is that of the body, at the
value `n`. -/
theorem sread_unused_nat {a : Ty} {t : Tm (.nat :: Γ) a} (h : needs t 0 = false) (n : Nat)
    (δ : PEnv Γ) (v : Val a) : SRead (.let_ .free t) δ v ↔ SRead t (.cons (.num n) δ) v :=
  ((sread_free_nat t δ v).trans (exists_congr fun _ => sread_unread h δ _ _ v)).trans (exists_unused n)

/-- **H1, a pair of numbers**, at the value `(n, m)`. -/
theorem sread_unused_pair {a : Ty} {t : Tm (.pair .nat .nat :: Γ) a} (h : needs t 0 = false)
    (n m : Nat) (δ : PEnv Γ) (v : Val a) :
    SRead (.let_ .free t) δ v ↔ SRead t (.cons (.pair (.num n) (.num m)) δ) v :=
  ((sread_free_pair t δ v).trans (exists_congr fun _ => exists_congr fun _ =>
    sread_unread h δ _ _ v)).trans (exists_unused_pair n m)

/-- info: 'Cleap.Bridge.A8Unused.let_unneeded_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms let_unneeded_iff
/-- info: 'Cleap.Bridge.A8Unused.sread_unused_nat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sread_unused_nat
/-- info: 'Cleap.Bridge.A8Unused.sread_unused_pair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sread_unused_pair

end Cleap.Bridge.A8Unused
