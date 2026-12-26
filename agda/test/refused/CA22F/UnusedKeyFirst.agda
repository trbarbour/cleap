{-# OPTIONS --safe --cubical-compatible #-}

-- y is requested before x and never drawn, so each path has rows with y false and with y true.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA22F.UnusedKeyFirst where

open import Kics.Base
open import CA20C.Controls using (x ; y)
open import CA22F.Span
open import CA22F.Controls

accepted : ordered? 2 (x , y , tt) 1 [] one-draw ≡ true
accepted = refl

refused : ordered? 2 (y , x , tt) 1 [] one-draw ≡ true
refused = refl
