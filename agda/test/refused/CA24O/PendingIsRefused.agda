{-# OPTIONS --safe --cubical-compatible #-}

-- A check that isn't finished, taken for a refusal of the number.
-- expect: UnequalTerms
-- because: suspended 1 != no-such-number of type Shown Nat
module CA24O.PendingIsRefused where

open import Kics.Base
open import CA11J.RoundsStores using (list)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (from-list)
open import CA23D.Limited hiding (refused)
open import Saved.Controls using (mine)
open import Saved.Header using (as-stored; save)
open import CA24O.Controls

opaque
  unfolding more-counted from-list

  accepted : ask 20 as-stored list (save mine 1 10) (work 9 ∷ []) ≡ showed ((no-such-number , 9) ∷ [])
  accepted = refl

  refused : ask 20 as-stored list (save mine 1 9) (work 8 ∷ []) ≡ showed ((no-such-number , 8) ∷ [])
  refused = refl
