{-# OPTIONS --safe --cubical-compatible #-}

-- Must be refused. Step CA37P: nobody has said whether the fee is due, and the caller gives a number all the same.
-- expect: UnequalTerms
-- because: choiceᴺ
module CA37P.StillOpen where

open import Kics.Base
open import CA19F.Queries using (bundle-offer)
open import CA37P.Route
open import CA37P.Till

neighbours : Settled-amount bundle-offer (with-due 2 (fee-maybe [] 4 1) 0) [] × Settled-amount bundle-offer (with-due 2 (fee-added [] 4 1) 0) []
neighbours = computed , number-after (5 , refl)

refused : Settled-amount bundle-offer (with-due 2 (fee-maybe [] 4 1) 0) []
refused = number-after (5 , refl)
