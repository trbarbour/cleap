{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34D: the parity numbers have sets with a union of 7 and of 8. With 0 in all four it is 8.
-- expect: UnequalTerms
-- because: 8 != 7 of type Nat
module CA34D.OneMore where

open import Kics.Base
open import CA33E.Tight using (regions)
open import CA34D.Controls

accepted : union-size (regions parity 1) ≡ 7
accepted = refl

refused : union-size (regions parity 0) ≡ 7
refused = refl
