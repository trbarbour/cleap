{-# OPTIONS --safe --cubical-compatible #-}

-- expect: UnequalTerms
-- because: 0 != 1
module CA39Q.Later where

open import Kics.Base
open import CA35B.Language using (meant)
open import CA39C.Controls using (needs-two; preferred; other)
open import CA39Q.Caller using (select)

neighbour : select (meant needs-two) 2 ≡ just preferred
neighbour = refl

wrong : select (meant needs-two) 2 ≡ just other
wrong = refl
