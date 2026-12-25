{-# OPTIONS --safe --cubical-compatible #-}

-- The run is over, and the answers are still in the state.
-- expect: UnequalTerms
-- because: != [] of type List Nat
module CA13C.NotCollected where

open import Kics.Base
open import CA11F.Controls using (at-root; sevens)
open import CA13C.Delivery

accepted : Settled (after (go 3 ∷ take ∷ []) (at-root 1 sevens))
accepted = tt , refl

refused : Settled (after (take ∷ go 3 ∷ []) (at-root 1 sevens))
refused = tt , refl
