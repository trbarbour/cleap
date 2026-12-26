{-# OPTIONS --safe --cubical-compatible #-}

-- No credit left, taken for a refusal of the text.
-- expect: UnequalTerms
-- because: != text-refused damaged of type Told
module CA24O.CreditIsText where

open import Kics.Base
open import CA11J.RoundsStores using (list)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (from-list)
open import CA23D.Limited hiding (refused)
open import Saved.Controls using (mine)
open import Saved.Header using (as-stored; save; damaged)
open import CA24O.Controls

opaque
  unfolding more-counted from-list

  accepted : ask 8 as-stored list (save mine 1 10) (work 8 ∷ []) ≡ showed ((out-of-credit 2 , 8) ∷ [])
  accepted = refl

  refused : ask 8 as-stored list (save mine 1 10) (work 8 ∷ []) ≡ text-refused damaged
  refused = refl
