{-# OPTIONS --safe --cubical-compatible #-}

-- Must be refused. Step CA36P: 7 is due, and the caller says that it is 8.
-- expect: UnequalTerms
-- because: ≡ Search.Programs.numᴸ 8
module CA36P.WrongNumber where

open import Kics.Base
open import CA19F.Queries using (bundle-offer)
open import CA34Q.Mapped using (numbers)
open import CA36P.Caller

neighbour : Amount bundle-offer (numbers 2 7 0)
neighbour = number (7 , refl)

refused : Amount bundle-offer (numbers 2 7 0)
refused = number (8 , refl)
