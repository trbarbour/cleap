{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20M: a price for each use of a number. Here one draw is used at both places of the
-- pair and three times in the sum. It is paid for once.
-- expect: UnequalTerms
-- because: cut != exhausted
module CA20M.PriceOfUses where

open import Kics.Base
open import Kics.Runtime using (status; exhausted)
open import CA19H.Rule using (rule)
open import CA20M.Outside using (threefold-of)

accepted : rule 2 0 2 ≡ status (threefold-of 7 2 2)
accepted = refl

wrong : rule 2 2 2 ≡ status (threefold-of 7 2 2)
wrong = refl
