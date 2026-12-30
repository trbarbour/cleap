{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35N: a miss is no place, so the first place has the number 0 also behind a miss.
-- expect: UnequalTerms
-- because: 0 != 1
module CA35N.MissTakesNoNumber where

open import Kics.Base
open import CA35N.Controls using (pass-of ; short)

accepted : snd (pass-of (nothing ∷ just short ∷ [])) ≡ nothing ∷ just 0 ∷ []
accepted = refl

refused : snd (pass-of (nothing ∷ just short ∷ [])) ≡ nothing ∷ just 1 ∷ []
refused = refl
