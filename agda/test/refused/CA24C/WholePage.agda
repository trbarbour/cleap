{-# OPTIONS --safe --cubical-compatible #-}

-- Two sessions on different stores whose second answers differ. A page for one answer stops
-- before that, and a page for as many answers as transitions shows it.
-- expect: UnequalTerms
-- because: 5 != 6 of type Nat
module CA24C.WholePage where

open import Kics.Base
open import CA11J.Rounds
open import CA11J.RoundsCertified using (more-is)
open import CA11J.RoundsStores
open import CA24C.Observed
open import CA24C.Controls using (place; two-answers)

opaque
  unfolding two-answers more-is

  accepted : replies-in list ((1 answers-within 4) ∷ []) (place list 2 (two-answers 5) 0) ≡ replies-in compressed ((1 answers-within 4) ∷ []) (place compressed 2 (two-answers 6) 0)
  accepted = refl

  refused : replies-in list ((4 answers-within 4) ∷ []) (place list 2 (two-answers 5) 0) ≡ replies-in compressed ((4 answers-within 4) ∷ []) (place compressed 2 (two-answers 6) 0)
  refused = refl
