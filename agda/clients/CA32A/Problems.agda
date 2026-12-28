{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32A: the generated programs of the guide's section 6 are problems of `Sums`. Agda
-- compares every place below with the generated ones.
module CA32A.Problems where

open import Kics.Base
open import Kics.Bag using (trans)
open import Kics.Runtime
open import Kics.Supplies using (Below; sides)
open import CA10F.Closed using (walk; single; Open)
open import CA11H.Closed using (only-if)
open import CA31A.Stock using (fitᴸ; joinedᴸ; heavyᴸ)
open import CA31A.Same using (guide)
open import CA32A.Sums

-- What the search returns, where `price` says how much one number of long pieces takes
closed-form : (price : Nat → Nat) (t b c fuel : Nat) → Outcome (Nat × Nat)
closed-form price t b c fuel = walk fuel b λ x f → walk f c λ y _ → only-if t (x + price y) (single (x , y))

-- The places of the two draws, as the generator chose them
for-x for-y : Supply
for-x = left (left (left []))
for-y = left (left (right (left [])))

private
  apart : (i : ID) → Below for-x i → Below for-y i → ⊥
  apart = sides (false ∷ []) (false ∷ false ∷ []) (left [])

  -- A call of `+`, and the second argument of one, for the supply that it was given
  called second : Supply → Supply
  called s = left (left (right (right s)))
  second s = left (right (right s))

  g₁ g₂ g₃ s₂ : Supply
  s₂ = second (left (right (right (right (left [])))))
  g₁ = left (right (right (left [])))
  g₂ = left (left (right (right (right (left [])))))
  g₃ = called (left (right (right (right (left [])))))

  -- The first argument is a sum too, in the problems with a connector.
  two three : Sum
  two   = add (called (second s₂)) the-draw the-draw
  three = add (left (left (right (second s₂)))) the-draw (add (called (left (right (second s₂)))) the-draw the-draw)

-- Three, four and five units for a long piece: y + (y + y), and one or two of connector
fit-price joined-price heavy-price : Nat → Nat
fit-price    y = y + (y + y)
joined-price y = (y + (y + y)) + y
heavy-price  y = (y + (y + y)) + (y + y)

module _ (t b c fuel : Nat) (δ : Decisions) (ox : Open for-x δ) (oy : Open for-y δ) where

  fit-closed : search fuel δ (guide fitᴸ t b c) ≡ closed-form fit-price t b c fuel
  fit-closed = followed-through g₁ g₂ g₃ for-x for-y apart (add (called s₂) the-draw two) t b c fuel δ ox oy

  joined-closed : search fuel δ (guide joinedᴸ t b c) ≡ closed-form joined-price t b c fuel
  joined-closed = followed-through g₁ g₂ g₃ for-x for-y apart (add (called s₂) three the-draw) t b c fuel δ ox oy

  heavy-closed : search fuel δ (guide heavyᴸ t b c) ≡ closed-form heavy-price t b c fuel
  heavy-closed = followed-through g₁ g₂ g₃ for-x for-y apart (add (called s₂) three two) t b c fuel δ ox oy
