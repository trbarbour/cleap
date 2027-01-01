{-# OPTIONS --safe --cubical-compatible #-}

-- Must be refused. Step CA37P: the caller of CA36P has to give the number before the decisions. With a choice in the amount there is none, also
-- if the customer has decided it.
-- expect: UnequalTerms
-- because: choiceᴺ
module CA37P.TooEarly where

open import Kics.Base
open import CA19F.Queries using (bundle-offer)
open import CA36P.Caller using (Amount ; number)
open import CA37P.Route using (Settled-amount ; number-after)
open import CA37P.Till

neighbour : Settled-amount bundle-offer (with-due 2 (fee-maybe [] 4 1) 0) ((false ∷ [] , true) ∷ [])
neighbour = number-after (5 , refl)

refused : Amount bundle-offer (with-due 2 (fee-maybe [] 4 1) 0)
refused = number (5 , refl)
