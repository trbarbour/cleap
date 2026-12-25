{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA16E: the renaming that Meaning.Unfold uses is the reference one. That module moves a
-- called body into its caller's scope, and holds a renaming as a row of variables.
module CA16E.Shared where

open import Kics.Base
open import Kics.Bag using (cong; trans; sym)
open import Meaning.Demand
open import Meaning.Unfold using (Renaming; renameVar; weaken; under)
import Meaning.Unfold as Unfold
open import CA16E.Rename

row : ∀ {Γ Δ} → Ren Γ Δ → Renaming Γ Δ
row {∅}     r = tt
row {Γ ▸ τ} r = row (r ∘ʳ there) , r here

look : ∀ {Γ Δ τ} (r : Ren Γ Δ) (x : Var Γ τ) → renameVar x (row r) ≡ r x
look r here      = refl
look r (there x) = look (r ∘ʳ there) x

private
  weaken-row : ∀ {Γ Δ σ} (r : Ren Γ Δ) → weaken {σ = σ} Γ (row r) ≡ row (there ∘ʳ r)
  weaken-row {∅}     r = refl
  weaken-row {Γ ▸ τ} r = cong (_, there (r here)) (weaken-row (r ∘ʳ there))

under-row : ∀ {Γ Δ σ} (r : Ren Γ Δ) → under {σ = σ} (row r) ≡ row (lift r)
under-row r = cong (_, here) (weaken-row r)

private
  cong₂ : {A B C : Set} (f : A → B → C) {a a′ : A} {b b′ : B} → a ≡ a′ → b ≡ b′ → f a b ≡ f a′ b′
  cong₂ f refl refl = refl

same-rename  : ∀ {Γ Δ τ} (r : Ren Γ Δ) (e : Exp Γ τ) → Unfold.rename (row r) e ≡ rename r e
same-rename* : ∀ {Γ Δ Φ} (r : Ren Γ Δ) (as : Args Γ Φ) → Unfold.renameArgs (row r) as ≡ rename* r as
same-rename r (var x)     = cong var (look r x)
same-rename r zeroᵉ       = refl
same-rename r (sucᵉ e)    = cong sucᵉ (same-rename r e)
same-rename r (pairᵉ a b) = cong₂ pairᵉ (same-rename r a) (same-rename r b)
same-rename r (a ⁇ᵉ b)    = cong₂ _⁇ᵉ_ (same-rename r a) (same-rename r b)
same-rename r failᵉ       = refl
same-rename r (bindᵉ e b) = cong₂ bindᵉ (same-rename r e) (trans (cong (λ u → Unfold.rename u b) (under-row r)) (same-rename (lift r) b))
same-rename r (call f as) = cong (call f) (same-rename* r as)
same-rename r (rec e z s) = cong₂ (λ { (a , b) c → rec a b c }) (cong₂ _,_ (same-rename r e) (same-rename r z))
  (trans (cong (λ u → Unfold.rename u s) (trans (cong under (under-row r)) (under-row (lift r)))) (same-rename (lift (lift r)) s))
same-rename* r ε        = refl
same-rename* r (as ▹ a) = cong₂ _▹_ (same-rename* r as) (same-rename r a)
