{-# OPTIONS --safe --cubical-compatible #-}

-- Must be refused. Step CA37P: the customer takes the fee, and the caller gives the price alone as the number that is due.
-- expect: UnequalTerms
-- because: ≡ Search.Programs.numᴸ 4
module CA37P.OtherBranch where

open import Kics.Base
open import Kics.Runtime using (Decisions)
open import CA19F.Queries using (bundle-offer)
open import CA37P.Route
open import CA37P.Till

private
  fee-is : Bool → Decisions
  fee-is f = (false ∷ [] , f) ∷ []

neighbours : Settled-amount bundle-offer (with-due 2 (fee-maybe [] 4 1) 0) (fee-is false) × Settled-amount bundle-offer (with-due 2 (fee-maybe [] 4 1) 0) (fee-is true)
neighbours = number-after (4 , refl) , number-after (5 , refl)

refused : Settled-amount bundle-offer (with-due 2 (fee-maybe [] 4 1) 0) (fee-is true)
refused = number-after (4 , refl)
