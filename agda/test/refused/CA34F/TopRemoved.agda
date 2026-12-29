{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34F: the tests take 1 out of the interval, and never the least triple, which is 4.
-- expect: UnequalTerms
-- because: true != false of type Bool
module CA34F.TopRemoved where

open import Kics.Base
open import CA34F.Controls
open import CA34F.Filter

accepted : allows one-bit-each 1 ≡ false
accepted = refl

refused : allows one-bit-each 4 ≡ false
refused = refl
