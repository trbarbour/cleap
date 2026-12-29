{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33T: the third number has no row. It has no place, and the next number's place follows on the last one's.
-- expect: UnequalTerms
-- because: 1 != 2 of type Nat
module CA33T.MissTakesNoPlace where

open import Kics.Base
open import CA33T.Controls using (asked)
open import CA33T.Many

accepted : places (asked (rule 2 3 2 1) (1 ∷ 4 ∷ 3 ∷ [])) ≡ just 0 ∷ nothing ∷ just 1 ∷ []
accepted = refl

refused : places (asked (rule 2 3 2 1) (1 ∷ 4 ∷ 3 ∷ [])) ≡ just 0 ∷ nothing ∷ just 2 ∷ []
refused = refl
