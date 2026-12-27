{-# OPTIONS --safe --cubical-compatible #-}

-- Where something follows the pair the status after the answer shows nothing.
-- expect: UnequalTerms
-- because: cut != exhausted of type Status
module CA27J.StatusInside where

open import Kics.Base
open import Kics.Runtime
open import CA11J.Rounds using (more; _answers-within_)
open import CA11J.RoundsCertified using (more-is)
open import CA11J.RoundsStores
open import CA25K.Probing
open import CA27J.Controls

opaque
  unfolding more more-is moreᶜ

  accepted : look list (1 answers-within 9) (by-rounds-in list 3 later) ≡ (7 ∷ [] , exhausted)
  accepted = refl

  refused : look list (1 answers-within 9) (later-more list) ≡ (7 ∷ [] , exhausted)
  refused = refl
