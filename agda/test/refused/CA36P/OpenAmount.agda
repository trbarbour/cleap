{-# OPTIONS --safe --cubical-compatible #-}

-- Must be refused. Step CA36P: 1 or 3 is due, by a choice. The caller says that it is 3.
-- expect: UnequalTerms
-- because: choiceᴺ
module CA36P.OpenAmount where

open import Kics.Base
open import CA19F.Queries using (change-offer)
open import Search.Programs using (numᴸ)
open import CA35P.Controls using (with-amount ; one-or-three)
open import CA36P.Caller

neighbour : Amount change-offer (with-amount (numᴸ 3))
neighbour = number (3 , refl)

without : Amount change-offer one-or-three
without = computed

refused : Amount change-offer one-or-three
refused = number (3 , refl)
