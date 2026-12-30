{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35N: a place that comes again keeps the number of its first time, and stays in front of the others.
-- expect: UnequalTerms
-- because: 0 != 1
module CA35N.LastTimeIsNoFirstTime where

open import Kics.Base
open import CA35N.Controls using (pass-of ; short ; long)

accepted : snd (pass-of (just short ∷ just long ∷ just short ∷ [])) ≡ just 0 ∷ just 1 ∷ just 0 ∷ []
accepted = refl

refused : snd (pass-of (just short ∷ just long ∷ just short ∷ [])) ≡ just 1 ∷ just 0 ∷ just 1 ∷ []
refused = refl
