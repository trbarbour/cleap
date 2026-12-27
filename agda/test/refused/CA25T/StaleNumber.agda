{-# OPTIONS --safe --cubical-compatible #-}

-- The guard that compares with the number in the text, after a page.
-- expect: UnequalTerms
-- because: != declined 8 5 of type
module CA25T.StaleNumber where

open import Kics.Base
open import Kics.Runtime using (cut)
open import CA11J.RoundsStores using (list; compressed)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA23D.Limited hiding (refused)
open import CA23D.Controls using (one)
open import CA24A.Declining using (passed; declined)
open import CA24O.Opening using (open-funded)
open import Saved.Controls using (small; the-deep; mine)
open import Saved.Header using (as-stored; save)
open import CA25T.Compared
open import CA25T.Controls

opaque
  unfolding more-counted more-countedᶜ from-list

  events : List Event
  events = work 9 ∷ one ∷ move-to compressed ∷ []

  accepted : ask 8 as-stored list 3 events ≡ saw ((passed there , 3) ∷ (passed (answered (1 ∷ []) 8 cut) , 0) ∷ (declined 8 5 , 0) ∷ [] , stored 8)
  accepted = refl

  refused : told-by (λ r → see-stale small 3 events r , stored 8) (open-funded small 8 60 as-stored the-deep list (save mine 1 3))
    ≡ saw ((passed there , 3) ∷ (passed (answered (1 ∷ []) 8 cut) , 0) ∷ (declined 8 5 , 0) ∷ [] , stored 8)
  refused = refl
