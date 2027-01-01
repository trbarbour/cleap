{-# OPTIONS --safe --cubical-compatible #-}

-- The claim that equal blocks are one, so that the second pair of equal blocks is the first one again
-- expect: UnequalTerms
-- because: true != false
module CA38G.EqualIsOne where

open import Kics.Base
open import CA36E.Controls using (five-points)
open import CA38G.Labels using (Choice)
open import CA38G.OfBlocks using (paid-log)

second : List (Choice × Nat) → Choice
second (_ ∷ (p , _) ∷ _) = p
second _                 = []

accepted : second (paid-log five-points 2) ≡ false ∷ false ∷ true ∷ true ∷ []
accepted = refl

refused-one : second (paid-log five-points 2) ≡ false ∷ false ∷ false ∷ true ∷ true ∷ []
refused-one = refl
