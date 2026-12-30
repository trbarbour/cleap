{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35P: an amount that is 1 or 3 is handed over as the number 1.
-- expect: UnequalTerms
-- because: sucᴸ (Search.Programs.numᴸ 0) of type Natᴸ
module CA35P.OpenAmount where

open import Kics.Base
open import Kics.Types
open import CA19F.Queries using (change-offer)
open import CA35P.Controls using (one-or-three)
open import CA35P.Skip

neighbour : Amount change-offer one-or-three
neighbour = computed

claim : Amount change-offer one-or-three
claim = number (1 , refl)
