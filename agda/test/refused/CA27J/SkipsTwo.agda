{-# OPTIONS --safe --cubical-compatible #-}

-- A caller that begins with the pages for 3 transitions misses the earliest pair.
-- expect: UnequalTerms
-- because: nothing != just 2 of type Maybe Nat
module CA27J.SkipsTwo where

open import Kics.Base
open import CA11J.Rounds using (more; _answers-within_)
open import CA11J.RoundsCertified using (more-is)
open import CA11J.RoundsStores
open import CA25K.Probing
open import CA27J.Controls

opaque
  unfolding more more-is moreᶜ

  accepted : result (views list compressed (by-rounds-in list 3 sooner) (by-rounds-in compressed 3 later)) (pages counts 4 2) ≡ just 2
  accepted = refl

  refused : result (views list compressed (by-rounds-in list 3 sooner) (by-rounds-in compressed 3 later)) (pages counts 3 3) ≡ just 2
  refused = refl
