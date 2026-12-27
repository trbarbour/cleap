{-# OPTIONS --safe --cubical-compatible #-}

-- Not every triple may be added. Four blocks with the same single tuple: the sum of the blocks and of all four triples, less all six pairs, is 2. If one of the four blocks is empty, it is the number.
-- expect: UnequalTerms
-- because: 2 != 1 of type Nat
module CA30D.Every where

open import Kics.Base
open import CA29D.Controls using (none ; by-table)
open import CA30D.Controls

accepted : with-every (four single single single none) ≡ by-table (four single single single none)
accepted = refl

refused : with-every (four single single single single) ≡ by-table (four single single single single)
refused = refl
