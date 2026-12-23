{-# OPTIONS --safe --cubical-compatible #-}

-- Puts the body of a definition without arguments in the place of its calls.
-- The terms of Meaning.Contract are written so, and the terms read from the
-- declarations keep the calls. This is the only difference allowed between them.
module Meaning.Unfold where

open import Kics.Base
open import Meaning.Demand

-- A variable of `Δ` for each one of `Γ`.
Renaming : Ctx → Ctx → Set
Renaming ∅       Δ = ⊤
Renaming (Γ ▸ τ) Δ = Renaming Γ Δ × Var Δ τ

renameVar : ∀ {Γ Δ τ} → Var Γ τ → Renaming Γ Δ → Var Δ τ
renameVar here      (r , y) = y
renameVar (there x) (r , _) = renameVar x r

weaken : ∀ {Δ σ} (Γ : Ctx) → Renaming Γ Δ → Renaming Γ (Δ ▸ σ)
weaken ∅       r       = tt
weaken (Γ ▸ τ) (r , y) = weaken Γ r , there y

under : ∀ {Γ Δ σ} → Renaming Γ Δ → Renaming (Γ ▸ σ) (Δ ▸ σ)
under {Γ} r = weaken Γ r , here

rename     : ∀ {Γ Δ τ} → Renaming Γ Δ → Exp Γ τ → Exp Δ τ
renameArgs : ∀ {Γ Δ Φ} → Renaming Γ Δ → Args Γ Φ → Args Δ Φ
rename r (var x)     = var (renameVar x r)
rename r zeroᵉ       = zeroᵉ
rename r (sucᵉ e)    = sucᵉ (rename r e)
rename r (pairᵉ a b) = pairᵉ (rename r a) (rename r b)
rename r (a ⁇ᵉ b)    = rename r a ⁇ᵉ rename r b
rename r failᵉ       = failᵉ
rename r (bindᵉ e b) = bindᵉ (rename r e) (rename (under r) b)
rename r (call f as) = call f (renameArgs r as)
rename r (rec e z s) = rec (rename r e) (rename r z) (rename (under (under r)) s)
renameArgs r ε        = ε
renameArgs r (as ▹ a) = renameArgs r as ▹ rename r a

unfold     : ∀ {Γ τ} → Exp Γ τ → Exp Γ τ
unfoldCall : ∀ {Γ Φ τ} → Exp Φ τ → Args Γ Φ → Exp Γ τ
unfoldArgs : ∀ {Γ Φ} → Args Γ Φ → Args Γ Φ
unfold (var x)     = var x
unfold zeroᵉ       = zeroᵉ
unfold (sucᵉ e)    = sucᵉ (unfold e)
unfold (pairᵉ a b) = pairᵉ (unfold a) (unfold b)
unfold (a ⁇ᵉ b)    = unfold a ⁇ᵉ unfold b
unfold failᵉ       = failᵉ
unfold (bindᵉ e b) = bindᵉ (unfold e) (unfold b)
unfold (call f as) = unfoldCall (unfold f) as
unfold (rec e z s) = rec (unfold e) (unfold z) (unfold s)
unfoldCall f ε        = rename tt f
unfoldCall f (as ▹ a) = call f (unfoldArgs as ▹ unfold a)
unfoldArgs ε        = ε
unfoldArgs (as ▹ a) = unfoldArgs as ▹ unfold a
