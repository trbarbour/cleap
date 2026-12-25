{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA16E, the reference: what it means to rename the variables of a source term. It is
-- written from the scoping rules of the source language alone. No reader of declarations, no
-- generator and no other renaming of this study is imported.
module CA16E.Rename where

open import Kics.Base
open import Kics.Bag using (cong; trans; sym)
open import Meaning.Demand

-- A variable of `Δ`, of the same type, for each one of `Γ`
Ren : Ctx → Ctx → Set
Ren Γ Δ = ∀ {τ} → Var Γ τ → Var Δ τ

infix 4 _≗_
_≗_ : ∀ {Γ Δ} → Ren Γ Δ → Ren Γ Δ → Set
_≗_ {Γ} r s = ∀ {τ} (x : Var Γ τ) → r x ≡ s x

idʳ : ∀ {Γ} → Ren Γ Γ
idʳ x = x

infixr 9 _∘ʳ_
_∘ʳ_ : ∀ {Γ Δ Θ} → Ren Δ Θ → Ren Γ Δ → Ren Γ Θ
(s ∘ʳ r) x = s (r x)

-- A variable of a context with something in front is the front one or an older one. Agda
-- would rather not match on a variable of `Γ ▸ σ` directly, since that needs `_▸_` to be
-- injective. So this is said for every context, by recursion on it.
Front : Ctx → Ty → Set
Front ∅       τ = ⊥
Front (Γ ▸ σ) τ = (σ ≡ τ) ⊎ Var Γ τ

front : ∀ {Φ τ} → Var Φ τ → Front Φ τ
front here      = inl refl
front (there x) = inr x

private
  AtFront Behind : (Φ : Ctx) → (∀ {τ} → Var Φ τ → Set) → Set
  AtFront ∅       P = ⊤
  AtFront (Γ ▸ σ) P = P here
  Behind ∅       P = ⊤
  Behind (Γ ▸ σ) P = ∀ {τ} (x : Var Γ τ) → P (there x)

  by-front : ∀ {Φ τ} (P : ∀ {τ} → Var Φ τ → Set) → AtFront Φ P → Behind Φ P → (x : Var Φ τ) → P x
  by-front P h t here      = h
  by-front P h t (there x) = t x

cases : ∀ {Γ σ} (P : ∀ {τ} → Var (Γ ▸ σ) τ → Set) → P here → (∀ {τ} (x : Var Γ τ) → P (there x)) → ∀ {τ} (x : Var (Γ ▸ σ) τ) → P x
cases P h t = by-front P h t

-- Under a binder, the bound variable stays itself. An older one is renamed AND stands one
-- place further away.
lift : ∀ {Γ Δ σ} → Ren Γ Δ → Ren (Γ ▸ σ) (Δ ▸ σ)
lift r x with front x
... | inl refl = here
... | inr y    = there (r y)

_ : ∀ {Γ Δ σ} (r : Ren Γ Δ) → lift {σ = σ} r here ≡ here
_ = λ r → refl
_ : ∀ {Γ Δ σ τ} (r : Ren Γ Δ) (x : Var Γ τ) → lift {σ = σ} r (there x) ≡ there (r x)
_ = λ r x → refl

-- The body of a function that is called has parameters of its own, so it isn't touched. The
-- step of a recursion stands under two binders, one after the other.
rename  : ∀ {Γ Δ τ} → Ren Γ Δ → Exp Γ τ → Exp Δ τ
rename* : ∀ {Γ Δ Φ} → Ren Γ Δ → Args Γ Φ → Args Δ Φ
rename r (var x)     = var (r x)
rename r zeroᵉ       = zeroᵉ
rename r (sucᵉ e)    = sucᵉ (rename r e)
rename r (pairᵉ a b) = pairᵉ (rename r a) (rename r b)
rename r (a ⁇ᵉ b)    = rename r a ⁇ᵉ rename r b
rename r failᵉ       = failᵉ
rename r (bindᵉ e b) = bindᵉ (rename r e) (rename (lift r) b)
rename r (call f as) = call f (rename* r as)
rename r (rec e z s) = rec (rename r e) (rename r z) (rename (lift (lift r)) s)
rename* r ε        = ε
rename* r (as ▹ a) = rename* r as ▹ rename r a

------------------------------------------------------------------------
-- The laws of `lift`

lift-cong : ∀ {Γ Δ σ} {r s : Ren Γ Δ} → r ≗ s → lift {σ = σ} r ≗ lift s
lift-cong {r = r} {s} e = cases (λ x → lift r x ≡ lift s x) refl λ x → cong there (e x)

lift-id : ∀ {Γ σ} → lift {σ = σ} (idʳ {Γ}) ≗ idʳ
lift-id = cases (λ x → lift idʳ x ≡ x) refl λ x → refl

lift-∘ : ∀ {Γ Δ Θ σ} (s : Ren Δ Θ) (r : Ren Γ Δ) → lift {σ = σ} (s ∘ʳ r) ≗ lift s ∘ʳ lift r
lift-∘ s r = cases (λ x → lift (s ∘ʳ r) x ≡ lift s (lift r x)) refl λ x → refl

-- There is no other choice: whatever keeps the bound variable and agrees with `r` on the
-- older ones is `lift r`.
lift-only : ∀ {Γ Δ σ} (r : Ren Γ Δ) (l : Ren (Γ ▸ σ) (Δ ▸ σ)) → l here ≡ here → l ∘ʳ there ≗ there ∘ʳ r → l ≗ lift r
lift-only r l new old = cases (λ x → l x ≡ lift r x) new old

------------------------------------------------------------------------
-- The laws of `rename`

private
  cong₂ : {A B C : Set} (f : A → B → C) {a a′ : A} {b b′ : B} → a ≡ a′ → b ≡ b′ → f a b ≡ f a′ b′
  cong₂ f refl refl = refl
  cong₃ : {A B C D : Set} (f : A → B → C → D) {a a′ : A} {b b′ : B} {c c′ : C} → a ≡ a′ → b ≡ b′ → c ≡ c′ → f a b c ≡ f a′ b′ c′
  cong₃ f refl refl refl = refl

rename-cong  : ∀ {Γ Δ τ} {r s : Ren Γ Δ} → r ≗ s → (e : Exp Γ τ) → rename r e ≡ rename s e
rename-cong* : ∀ {Γ Δ Φ} {r s : Ren Γ Δ} → r ≗ s → (as : Args Γ Φ) → rename* r as ≡ rename* s as
rename-cong e (var x)     = cong var (e x)
rename-cong e zeroᵉ       = refl
rename-cong e (sucᵉ a)    = cong sucᵉ (rename-cong e a)
rename-cong e (pairᵉ a b) = cong₂ pairᵉ (rename-cong e a) (rename-cong e b)
rename-cong e (a ⁇ᵉ b)    = cong₂ _⁇ᵉ_ (rename-cong e a) (rename-cong e b)
rename-cong e failᵉ       = refl
rename-cong e (bindᵉ a b) = cong₂ bindᵉ (rename-cong e a) (rename-cong (lift-cong e) b)
rename-cong e (call f as) = cong (call f) (rename-cong* e as)
rename-cong e (rec a z s) = cong₃ rec (rename-cong e a) (rename-cong e z) (rename-cong (lift-cong (lift-cong e)) s)
rename-cong* e ε        = refl
rename-cong* e (as ▹ a) = cong₂ _▹_ (rename-cong* e as) (rename-cong e a)

rename-id  : ∀ {Γ τ} (e : Exp Γ τ) → rename idʳ e ≡ e
rename-id* : ∀ {Γ Φ} (as : Args Γ Φ) → rename* idʳ as ≡ as
rename-id (var x)     = refl
rename-id zeroᵉ       = refl
rename-id (sucᵉ e)    = cong sucᵉ (rename-id e)
rename-id (pairᵉ a b) = cong₂ pairᵉ (rename-id a) (rename-id b)
rename-id (a ⁇ᵉ b)    = cong₂ _⁇ᵉ_ (rename-id a) (rename-id b)
rename-id failᵉ       = refl
rename-id (bindᵉ e b) = cong₂ bindᵉ (rename-id e) (trans (rename-cong lift-id b) (rename-id b))
rename-id (call f as) = cong (call f) (rename-id* as)
rename-id (rec e z s) = cong₃ rec (rename-id e) (rename-id z)
  (trans (rename-cong (λ x → trans (lift-cong lift-id x) (lift-id x)) s) (rename-id s))
rename-id* ε        = refl
rename-id* (as ▹ a) = cong₂ _▹_ (rename-id* as) (rename-id a)

rename-∘  : ∀ {Γ Δ Θ τ} (s : Ren Δ Θ) (r : Ren Γ Δ) (e : Exp Γ τ) → rename (s ∘ʳ r) e ≡ rename s (rename r e)
rename-∘* : ∀ {Γ Δ Θ Φ} (s : Ren Δ Θ) (r : Ren Γ Δ) (as : Args Γ Φ) → rename* (s ∘ʳ r) as ≡ rename* s (rename* r as)
rename-∘ s r (var x)     = refl
rename-∘ s r zeroᵉ       = refl
rename-∘ s r (sucᵉ e)    = cong sucᵉ (rename-∘ s r e)
rename-∘ s r (pairᵉ a b) = cong₂ pairᵉ (rename-∘ s r a) (rename-∘ s r b)
rename-∘ s r (a ⁇ᵉ b)    = cong₂ _⁇ᵉ_ (rename-∘ s r a) (rename-∘ s r b)
rename-∘ s r failᵉ       = refl
rename-∘ s r (bindᵉ e b) = cong₂ bindᵉ (rename-∘ s r e) (trans (rename-cong (lift-∘ s r) b) (rename-∘ (lift s) (lift r) b))
rename-∘ s r (call f as) = cong (call f) (rename-∘* s r as)
rename-∘ s r (rec e z b) = cong₃ rec (rename-∘ s r e) (rename-∘ s r z)
  (trans (rename-cong (λ x → trans (lift-cong (lift-∘ s r) x) (lift-∘ (lift s) (lift r) x)) b) (rename-∘ (lift (lift s)) (lift (lift r)) b))
rename-∘* s r ε        = refl
rename-∘* s r (as ▹ a) = cong₂ _▹_ (rename-∘* s r as) (rename-∘ s r a)

-- Extending under a binder. A term that is moved under a new binder can be renamed before
-- or after the move. After it, the renaming is the lifted one.
under-binder : ∀ {Γ Δ σ τ} (r : Ren Γ Δ) (e : Exp Γ τ) → rename (lift {σ = σ} r) (rename there e) ≡ rename there (rename r e)
under-binder r e = trans (sym (rename-∘ (lift r) there e)) (rename-∘ there r e)

------------------------------------------------------------------------
-- A renaming that can be undone, such as an exchange of parameters

record Perm (Γ Δ : Ctx) : Set where
  field
    to      : Ren Γ Δ
    from    : Ren Δ Γ
    from-to : from ∘ʳ to ≗ idʳ
    to-from : to ∘ʳ from ≗ idʳ
open Perm public

inverse : ∀ {Γ Δ} → Perm Γ Δ → Perm Δ Γ
inverse p = record { to = from p ; from = to p ; from-to = to-from p ; to-from = from-to p }

undone : ∀ {Γ Δ τ} (p : Perm Γ Δ) (e : Exp Γ τ) → rename (from p) (rename (to p) e) ≡ e
undone p e = trans (sym (rename-∘ (from p) (to p) e)) (trans (rename-cong (from-to p) e) (rename-id e))
