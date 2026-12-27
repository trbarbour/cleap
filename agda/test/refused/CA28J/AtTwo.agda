{-# OPTIONS --safe --cubical-compatible #-}

-- With first limit 0 the page for 2 transitions doesn't show the answer on the left yet.
-- The one for 3 does.
-- expect: UnequalTerms
-- because: [] != 7 ∷ [] of type List Nat
module CA28J.AtTwo where

open import Kics.Base
open import CA11J.Rounds using (more; _answers-within_)
open import CA11J.RoundsCertified using (more-is)
open import CA11J.RoundsStores
open import Kics.Runtime using (cut)
open import CA25K.Probing
open import CA28J.Controls
open import CA28J.Roots

opaque
  unfolding more more-is moreᶜ

  accepted : look compressed (3 answers-within 3) (start compressed on-left) ≡ (7 ∷ [] , cut)
  accepted = refl

  refused : look compressed (2 answers-within 2) (start compressed on-left) ≡ (7 ∷ [] , cut)
  refused = refl
