{-# OPTIONS --safe --cubical-compatible #-}

-- A hidden name as a second factor: each of the two tuples has two rows, but it counts once.
-- expect: UnequalTerms
-- because: 10 != 20
module CA33G.RowsCounted where

open import Kics.Base
open import CA27F.Controls using (one-of)
open import CA32G.Controls using (first-only)
open import CA33G.Sum

accepted : sum-mass (first-only ∷ first-only ∷ []) (one-of []) ≡ 10
accepted = refl

refused : sum-mass (first-only ∷ first-only ∷ []) (one-of []) ≡ 20
refused = refl
