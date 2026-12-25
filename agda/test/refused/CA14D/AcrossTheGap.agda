{-# OPTIONS --safe --cubical-compatible #-}

-- With one unit of fuel less, the payment between the ends isn't affordable, and the answer is no span.
-- expect: UnequalTerms
-- because: ends 2 != span 0 2 of type Answer
module CA14D.AcrossTheGap where

open import Kics.Base
open import CA14D.Solver

accepted : affordable 2 2 2 4 ≡ span 0 2
accepted = refl

refused : affordable 2 2 2 3 ≡ span 0 2
refused = refl
