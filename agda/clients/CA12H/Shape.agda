{-# OPTIONS --safe --cubical-compatible #-}

-- A source term as a row of numbers, so that two terms can be shown to differ by
-- computation. Equal terms have equal rows; that equal rows come from equal terms is
-- not claimed, and nothing rests on it: a comparison that SUCCEEDS is `refl` between
-- the terms.
module CA12H.Shape where

open import Kics.Base
open import Meaning.Demand

private
  index : ∀ {Γ τ} → Var Γ τ → Nat
  index here      = zero
  index (there x) = suc (index x)

-- Each constructor has its own number; a variable's index follows it.
shape     : ∀ {Γ τ} → Exp Γ τ → List Nat
shapeArgs : ∀ {Γ Δ} → Args Γ Δ → List Nat
shape (var x)     = 0 ∷ index x ∷ []
shape zeroᵉ       = 1 ∷ []
shape (sucᵉ e)    = 2 ∷ shape e
shape (pairᵉ a b) = 3 ∷ (shape a ++ shape b)
shape (a ⁇ᵉ b)    = 4 ∷ (shape a ++ shape b)
shape failᵉ       = 5 ∷ []
shape (bindᵉ e b) = 6 ∷ (shape e ++ shape b)
shape (call f as) = 7 ∷ (shape f ++ shapeArgs as)
shape (rec e z s) = 8 ∷ (shape e ++ (shape z ++ shape s))
shapeArgs ε        = 9 ∷ []
shapeArgs (as ▹ a) = 10 ∷ (shapeArgs as ++ shape a)
