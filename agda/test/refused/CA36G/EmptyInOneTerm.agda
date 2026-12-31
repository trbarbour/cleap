{-# OPTIONS --safe --cubical-compatible #-}

-- The claim that a pair which has no mass in the first of two terms is empty
-- expect: UnequalTerms
-- because: false != true
module CA36G.EmptyInOneTerm where

open import Kics.Base
open import CA33G.Controls using (one-or-other)
open import CA34G.Forests using (lowest)
open import CA35G.Exact using (size)
open import CA35G.Refining
open import CA36G.Controls using (last-one)
open import CA36G.Sparse

accepted : no-mass (0 ∷ 0 ∷ []) ≡ true
accepted = refl

refused-one : no-mass (0 ∷ 2 ∷ []) ≡ true
refused-one = refl
