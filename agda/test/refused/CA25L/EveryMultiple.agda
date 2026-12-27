{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25L: with coins of 4 and 6, 24 has a solution between those with a 0. A step of
-- 6 coins of 4, as for coins without a common divisor, would miss it.
-- expect: UnequalTerms
-- because: 3 != 0
module CA25L.EveryMultiple where

open import Kics.Base
open import CA25L.Enumerate

accepted : line₂ 3 5 24 9 9 ≡ (6 , 0) ∷ (3 , 2) ∷ (0 , 4) ∷ []
accepted = refl

wrong : line₂ 3 5 24 9 9 ≡ (6 , 0) ∷ (0 , 4) ∷ []
wrong = refl
