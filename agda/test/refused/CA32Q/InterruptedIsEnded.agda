{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32Q: a hunt that was interrupted is taken for a search that ends.
-- expect: UnequalTerms
-- because: Kics.Runtime.exhausted != cut
module CA32Q.InterruptedIsEnded where

open import Kics.Base
open import Kics.Runtime using (status; cut)
open import CA32Q.Controls using (says; two-route; two-reply; hasty)

neighbour : (hasty (says 5 97 [] (two-route 1 1)) ≡ cut) × (status (two-reply 5 96 2) ≡ cut)
neighbour = refl , refl

claim : hasty (says 5 96 [] (two-route 1 1)) ≡ cut
claim = refl
