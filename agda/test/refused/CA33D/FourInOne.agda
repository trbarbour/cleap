{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33D: four blocks share a tuple. The sum without the check of the classes counts it twice,
-- so it says 16 where the union has 15.
-- expect: UnequalTerms
-- because: 16 != 15 of type Nat
module CA33D.FourInOne where

open import Kics.Base
open import CA29D.Controls using (by-table)
open import CA32D.Controls using (four-bits)
open import CA33D.Controls

accepted : unchecked (fst four-bits) ≡ by-table (fst four-bits)
accepted = refl

refused : unchecked four-bits ≡ by-table four-bits
refused = refl
