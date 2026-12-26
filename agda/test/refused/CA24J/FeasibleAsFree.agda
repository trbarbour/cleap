{-# OPTIONS --safe --cubical-compatible #-}

-- The guard holds of half of the rows, so the block isn't sure to win any.
-- expect: UnequalTerms
-- because: 0 != 8 of type Nat
module CA24J.FeasibleAsFree where

open import Kics.Base
open import CA14C.Program using (bit ; _≐_)
open import CA20C.Controls using (x ; y)
open import CA24J.Count
open import CA24J.Controls

accepted : least (at 0 [] (on (x , x , tt) (first ≐ second ∷ []))) ≡ 8
accepted = refl

refused : least (at 0 [] (on (x , y , tt) (first ≐ second ∷ []))) ≡ 8
refused = refl
