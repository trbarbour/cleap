{-# OPTIONS --safe --cubical-compatible #-}

-- If the search goes on after L, the page for L isn't over, and its status doesn't tell the
-- place. If it ends at L it does.
-- expect: UnequalTerms
-- because: cut != exhausted of type Status
module CA27T.StatusAfter where

open import Kics.Base
open import Kics.Runtime
open import CA11J.Rounds using (more; _answers-within_)
open import CA11J.RoundsCertified using (more-is)
open import CA11J.RoundsStores
open import CA25K.Probing using (look)
open import CA27T.Controls
open import CA27T.Family

opaque
  unfolding more more-is moreᶜ

  accepted : look list (1 answers-within 2) (ends-at-2 list (nothing ∷ just 7 ∷ [])) ≡ (7 ∷ [] , exhausted)
  accepted = refl

  refused : look list (1 answers-within 2) (candidate 7 list 0 2 1) ≡ (7 ∷ [] , exhausted)
  refused = refl
