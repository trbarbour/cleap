{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34T: the same places and the same references in the other order are the rows of other numbers.
-- expect: UnequalTerms
-- because: true != false of type Bool
module CA34T.OtherOrderIsOtherRows where

open import Kics.Base
open import CA34T.Controls using (from-across ; asked ; row-1 ; row-3)
open import CA33T.Many using (rule)
open import CA34T.Once

opaque
  unfolding encode decode

  accepted : from-across (asked (rule 2 3 2 1) (1 ∷ 3 ∷ 1 ∷ [])) ≡ inr (just row-1 ∷ just row-3 ∷ just row-1 ∷ [])
  accepted = refl

  refused : from-across (asked (rule 2 3 2 1) (3 ∷ 1 ∷ 3 ∷ [])) ≡ inr (just row-1 ∷ just row-3 ∷ just row-1 ∷ [])
  refused = refl
