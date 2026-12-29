{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34H: with one answer less the verdict for the wheel isn't a number.
-- expect: UnequalTerms
-- because: nothing != just 62 of type Maybe Nat
module CA34H.OneMissing where

open import Kics.Base
open import CA34H.Controls

accepted : number-of (said wheel (needed wheel)) ≡ just 62
accepted = refl

refused : number-of (said wheel (but-one (needed wheel))) ≡ just 62
refused = refl
