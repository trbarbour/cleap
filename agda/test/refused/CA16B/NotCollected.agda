{-# OPTIONS --safe --cubical-compatible #-}

-- The run is over, and the answers are still in the compressed state.
-- expect: UnequalTerms
-- because: != [] of type List Nat
module CA16B.NotCollected where

open import Kics.Base
open import CA11F.Controls using (sevens)
open import CA13B.Controls using (root)
open import CA13C.Delivery using (go; take)
open import CA16B.Run

accepted : Settled (after (go 3 ∷ take ∷ []) (root 1 sevens))
accepted = tt , refl

refused : Settled (after (take ∷ go 3 ∷ []) (root 1 sevens))
refused = tt , refl
