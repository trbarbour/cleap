{-# OPTIONS --safe --cubical-compatible #-}

-- Two positions with one key cost one unit. A client that compares the fuel with the length of the word reports a cut.
-- expect: UnequalTerms
-- because: != [] of type List (Bits 2)
module CA19A.LengthCharged where

open import Kics.Base
open import Kics.Runtime
open import CA14C.Program
open import CA19A.Client
open import CA19A.Controls

accepted : search 1 [] (program 2 twice [] whole) ≡ outcome-at 1 2 [] twice [] whole
accepted = refl

refused : search 1 [] (program 2 twice [] whole) ≡ by-length 1 2 [] twice []
refused = refl
