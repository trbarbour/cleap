{-# OPTIONS --safe --cubical-compatible #-}

-- The guard restricts nothing only because x was decided before.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA24J.DecisionForgotten where

open import Kics.Base
open import CA14C.Program using (bit ; _≐_)
open import CA20C.Controls using (x ; y)
open import CA24J.Count
open import CA24J.Controls

accepted : free 2 ((x , true) ∷ []) (x , y , tt) (first ≐ bit true ∷ []) ≡ true
accepted = refl

refused : free 2 [] (x , y , tt) (first ≐ bit true ∷ []) ≡ true
refused = refl
