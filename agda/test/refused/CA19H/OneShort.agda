{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19H: with one unit less than the two bounds the query is cut, although all three
-- payments are there.
-- expect: UnequalTerms
-- because: exhausted != cut
module CA19H.OneShort where

open import Kics.Base
open import Kics.Runtime
open import CA11H.Workload using (tied; result)
open import CA19H.Rule

accepted : rule 4 2 6 ≡ status (result tied 4 4 2 6)
accepted = refl

wrong : rule 4 2 6 ≡ status (result tied 4 4 2 5)
wrong = refl
