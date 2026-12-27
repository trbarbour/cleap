{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28O, what runs: a query after some decisions. Its numbers and its tree are made
-- anew with these decisions taken, and then searched with nothing decided. So a draw that
-- was decided for a value is a numeral, and the keys behind it are no longer in the query.
module CA28O.Preset where

open import Kics.Base
open import Kics.Runtime using (Decisions; decided; Tree; ret; choice; fail)
open import Kics.Types
open import Link.Read using (Envᴸ; valueᴸ)
open import Meaning.Demand using (Ctx; ∅; _▸_; Var; here; there; nat; _⊗_)
open import CA19F.Package using (Route; hints-for; plain)
open import CA19F.Program using (Point; point)

pick : {A : Set} → Maybe Bool → A → A → A → A
pick (just false) l r c = l
pick (just true)  l r c = r
pick nothing      l r c = c

module _ (δ : Decisions) where

  resolve : Natᴸ → Natᴸ
  resolve zeroᴸ           = zeroᴸ
  resolve (sucᴸ a)        = sucᴸ (resolve a)
  resolve (choiceᴺ i l r) = pick (decided i δ) (resolve l) (resolve r) (choiceᴺ i (resolve l) (resolve r))
  resolve failᴺ           = failᴺ

  resolve-pair : Pairᴸ → Pairᴸ
  resolve-pair (pairᴸ a b)     = pairᴸ (resolve a) (resolve b)
  resolve-pair (choiceᴾ i l r) = pick (decided i δ) (resolve-pair l) (resolve-pair r) (choiceᴾ i (resolve-pair l) (resolve-pair r))
  resolve-pair failᴾ           = failᴾ

  -- Only the numbers: a sum has no other variables.
  resolve-all : (Γ : Ctx) → Envᴸ Γ → Envᴸ Γ
  resolve-all ∅             γ       = γ
  resolve-all (Γ ▸ nat)     (γ , a) = resolve-all Γ γ , resolve a
  resolve-all (Γ ▸ (_ ⊗ _)) (γ , p) = resolve-all Γ γ , p

  -- Each variable's number, with the decisions taken
  value-after : {Γ : Ctx} (γ : Envᴸ Γ) (x : Var Γ nat) → valueᴸ x (resolve-all Γ γ) ≡ resolve (valueᴸ x γ)
  value-after γ       here                  = refl
  value-after (γ , _) (there {σ = nat} x)   = value-after γ x
  value-after (γ , _) (there {σ = _ ⊗ _} x) = value-after γ x

  resolve-point : Point → Point
  resolve-point (point {Γ} g s γ p) = point g s (resolve-all Γ γ) (resolve-pair p)

  route-after : Route → Route
  route-after (hints-for t P) = hints-for t (resolve-point P)
  route-after plain           = plain

  -- The tree of the ordinary search
  tree-after : {A : Set} → Tree A → Tree A
  tree-after (ret v)        = ret v
  tree-after (choice i l r) = pick (decided i δ) (tree-after l) (tree-after r) (choice i (tree-after l) (tree-after r))
  tree-after fail           = fail
