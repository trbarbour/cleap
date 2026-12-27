{-# OPTIONS --safe --cubical-compatible #-}

-- A digit for each requested key, although the block says that y is the complement of x. That counts the assignments that lose, too. Without the guard it is right.
-- expect: UnequalTerms
-- because: 2 != 3 of type Nat
module CA26F.DigitForEach where

open import Kics.Base
open import CA20C.Controls using (xyz)
open import CA26F.Block using (digits ; solutions)
open import CA26F.Controls

accepted : digits 3 (solutions 3 xyz [] 2 yx []) ≡ just 3
accepted = refl

refused : digits 3 (solutions 3 xyz [] 2 yx unlike) ≡ just 3
refused = refl
