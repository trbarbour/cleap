{-# OPTIONS --safe --cubical-compatible #-}

-- One layer earlier: the definitions that the HOST has after elaboration, against
-- handwritten ones. Neither reader of the study is used. The last part shows why this
-- layer can't stand for the written text.
module CA12H.Elaborated where

open import Kics.Base
open import Kics.Source
open import Kics.Examples
open import Agda.Builtin.Reflection

macro
  definitionOf : Name → Term → TC ⊤
  definitionOf f hole = bindTC (getDefinition f) λ d → bindTC (quoteTC d) (unify hole)

private
  shown hidden′ : {A : Set} → A → Arg A
  shown   = arg (arg-info visible (modality relevant quantity-ω))
  hidden′ = arg (arg-info hidden (modality relevant quantity-ω))

  body : Term → Definition
  body t = function (clause [] [] t ∷ [])

  coinᵀ x₀ Natᵀ Pairᵀ 0ᵀ : Term
  coinᵀ = def (quote coin) []
  x₀    = var 0 []
  Natᵀ  = def (quote Nat) []
  Pairᵀ = def (quote Pair) []
  0ᵀ    = lit (nat 0)

  -- `bind x ⇐ e inn b`, with the types of the bound value and of the result
  bindᵀ : Type → Type → Term → Term → Term
  bindᵀ A B e b = def (quote share) (hidden′ A ∷ hidden′ B ∷ shown e ∷ shown (lam visible (abs "x" b)) ∷ [])
  plusᵀ : Term → Term → Term
  plusᵀ a b = def (quote _+_) (shown a ∷ shown b ∷ [])
  freshᵀ : Type → Term → Term
  freshᵀ A e = def (quote fresh) (hidden′ A ∷ shown e ∷ [])

shared-definition : definitionOf sharedCoin ≡ body (bindᵀ Natᵀ Natᵀ coinᵀ (plusᵀ x₀ x₀))
shared-definition = refl
fresh-definition : definitionOf freshCoins ≡ body (plusᵀ coinᵀ (freshᵀ Natᵀ coinᵀ))
fresh-definition = refl
equal-definition : definitionOf twoWayPair
  ≡ body (bindᵀ Natᵀ Pairᵀ (def (quote _⁇_) (hidden′ Natᵀ ∷ shown 0ᵀ ∷ shown 0ᵀ ∷ [])) (con (quote pair) (shown x₀ ∷ shown x₀ ∷ [])))
equal-definition = refl

-- `letFresh = let x = fresh coin in x + x`. The text has one name for one draw, and
-- the host has written the draw out twice before any reader can look.
let-definition : definitionOf letFresh ≡ body (plusᵀ (freshᵀ Natᵀ coinᵀ) (freshᵀ Natᵀ coinᵀ))
let-definition = refl
