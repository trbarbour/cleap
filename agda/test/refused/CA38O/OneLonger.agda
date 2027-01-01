{-# OPTIONS --safe --cubical-compatible #-}

-- e 12 has four characters.
-- expect: UnequalTerms
-- because: too-long != fine of type Verdict
module CA38O.OneLonger where

open import Kics.Base
open import CA38O.Check

four : check 4 2 (101 ∷ 32 ∷ 49 ∷ 50 ∷ []) ≡ fine
four = refl

three : check 3 2 (101 ∷ 32 ∷ 49 ∷ 50 ∷ []) ≡ fine
three = refl
