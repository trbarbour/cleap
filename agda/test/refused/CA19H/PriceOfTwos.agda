{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19H: a coin of two costs one unit of fuel, as a coin of one does. The rule counts
-- coins and not what they are worth.
-- expect: UnequalTerms
-- because: cut != exhausted
module CA19H.PriceOfTwos where

open import Kics.Base
open import Kics.Runtime
open import CA11H.Workload using (tied; result)
open import CA19H.Rule

accepted : rule 1 2 3 ≡ status (result tied 5 1 2 3)
accepted = refl

wrong : rule 1 (2 + 2) 3 ≡ status (result tied 5 1 2 3)
wrong = refl
