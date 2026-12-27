{-# OPTIONS --safe --cubical-compatible #-}

-- A caller that halves takes page equality for monotone. It finds 5, and the first
-- difference is at 3.
-- expect: UnequalTerms
-- because: 5 != 3 of type Nat
module CA25K.Halving where

open import Kics.Base
open import CA11J.Rounds using (more; _answers-within_)
open import CA11J.RoundsCertified using (more-is)
open import CA11J.RoundsStores
open import CA25K.Probing
open import CA25K.Controls

opaque
  unfolding more more-is moreᶜ

  accepted : result (views list compressed (start list (sooner-and 5)) (start compressed (later-and 6))) (by-pages counts 5) ≡ just 3
  accepted = refl

  refused : result (views list compressed (start list (sooner-and 5)) (start compressed (later-and 6))) (by-halves 5) ≡ just 3
  refused = refl
