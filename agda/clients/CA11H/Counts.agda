{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11H: what a search meets, counted along the runtime's own search with its list
-- of decisions. The other engines have the same outcome (CA10J.Agreement), and these
-- counts are no claim about what they do inside, nor about what a lazy client leaves out.
module CA11H.Counts where

open import Kics.Base
open import Kics.Runtime

record Met : Set where
  constructor met
  field
    opened followed returned failed stopped : Nat    -- choices opened, choices already decided; leaves: answers, failures, cuts

infixl 6 _⊕_
_⊕_ : Met → Met → Met
met a b c d e ⊕ met a′ b′ c′ d′ e′ = met (a + a′) (b + b′) (c + c′) (d + d′) (e + e′)

-- Over the whole search, and up to the first answer: there the right side is left out
-- when the left one has an answer.
data Extent : Set where
  whole until-first : Extent

found : Met → Bool
found (met _ _ zero    _ _) = false
found (met _ _ (suc _) _ _) = true

then : Extent → Met → Met → Met
then whole       a b = a ⊕ b
then until-first a b with found a
... | true  = a
... | false = a ⊕ b

count  : {A : Set} → Extent → Nat → Decisions → Tree A → Met
countC : {A : Set} → Extent → Maybe Bool → Nat → Decisions → ID → Tree A → Tree A → Met
count x n δ (ret _)        = met 0 0 1 0 0
count x n δ (choice i l r) = countC x (decided i δ) n δ i l r
count x n δ fail           = met 0 0 0 1 0
countC x (just false) n       δ i l r = met 0 1 0 0 0 ⊕ count x n δ l
countC x (just true)  n       δ i l r = met 0 1 0 0 0 ⊕ count x n δ r
countC x nothing      zero    δ i l r = met 0 0 0 0 1
countC x nothing      (suc n) δ i l r = met 1 0 0 0 0 ⊕ then x (count x n ((i , false) ∷ δ) l) (count x n ((i , true) ∷ δ) r)
