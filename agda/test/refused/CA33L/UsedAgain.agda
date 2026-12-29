{-# OPTIONS --safe --cubical-compatible #-}

-- A session asks for a clear and then looks up again. Its three places stay when the sibling goes. Without the lookup they go.
-- expect: UnequalTerms
-- because: 3 != 0 of type Nat
module CA33L.UsedAgain where

open import Kics.Base
open import CA30K.Pool using (clear ; lookup ; release)
open import CA32L.Controls using (_then_)
open import CA33L.Controls using (costs ; two-share)

accepted : costs 2 9 (two-share then clear 1 [] ∷ release 0 ∷ []) ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 0 ∷ []
accepted = refl

refused : costs 2 9 (two-share then clear 1 [] ∷ lookup 1 5 ∷ release 0 ∷ []) ≡ 0 ∷ 3 ∷ 3 ∷ 3 ∷ 3 ∷ 0 ∷ []
refused = refl
