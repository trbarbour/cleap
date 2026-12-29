{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33P: a hunt whose credit is spent is taken for a search that ends.
-- expect: UnequalTerms
-- because: Kics.Runtime.exhausted != cut
module CA33P.NothingFoundIsEnded where

open import Kics.Base
open import Kics.Runtime using (status; cut)
open import CA32Q.Controls using (says)
open import CA33P.Controls using (three-route; three-reply; hasty)
open import CA33P.Rule using (four-rounds)

neighbour : (hasty (says 525 525 [] (three-route 1 1)) ≡ cut) × (status (three-reply four-rounds 3) ≡ cut)
neighbour = refl , refl

claim : hasty (says 420 420 [] (three-route 1 1)) ≡ cut
claim = refl
