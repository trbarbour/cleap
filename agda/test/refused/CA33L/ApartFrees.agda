{-# OPTIONS --safe --cubical-compatible #-}

-- Two sessions give up different sides, so nothing goes. If both give up the same side, its two places go.
-- expect: UnequalTerms
-- because: 5 != 3 of type Nat
module CA33L.ApartFrees where

open import Kics.Base
open import CA30K.Pool using (clear)
open import CA32L.Controls using (_then_)
open import CA33L.Controls using (costs ; both-sides)

accepted : costs 2 9 (both-sides then clear 0 (true ∷ []) ∷ clear 1 (true ∷ []) ∷ []) ≡ 0 ∷ 3 ∷ 5 ∷ 5 ∷ 5 ∷ 3 ∷ []
accepted = refl

refused : costs 2 9 (both-sides then clear 0 (true ∷ []) ∷ clear 1 (false ∷ []) ∷ []) ≡ 0 ∷ 3 ∷ 5 ∷ 5 ∷ 5 ∷ 3 ∷ []
refused = refl
