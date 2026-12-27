{-# OPTIONS --safe --cubical-compatible #-}

-- A page charged with its quota, offered with what the right account shows.
-- expect: UnequalTerms
-- because: != 3 of type Nat
module CA26H.QuotaCharged where

open import Kics.Base
open import Kics.Runtime using (cut)
open import CA11J.RoundsStores using (list)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA23D.Limited hiding (refused)
open import Saved.Header using (as-stored)
open import Saved.Controls using (small; the-deep; mine)
open import Saved.Header using (save)
open import CA26H.Paged
open import CA26H.Compared
open import CA26H.Controls

opaque
  unfolding more-counted more-countedᶜ from-list

  accepted : ask 0 9 as-stored list 0 two-pages ≡ saw ((passed (answered (2 ∷ []) 3 cut) , (0 , 3)) ∷ (passed (answered (1 ∷ []) 8 cut) , (0 , 5)) ∷ [] , stored 8)
  accepted = refl

  refused′ : told-by (λ r → see-by-quota small two-pages r , stored 8) (open-paged small 0 9 60 as-stored the-deep list (save mine 1 0))
    ≡ saw ((passed (answered (2 ∷ []) 3 cut) , (0 , 3)) ∷ (passed (answered (1 ∷ []) 8 cut) , (0 , 5)) ∷ [] , stored 8)
  refused′ = refl
