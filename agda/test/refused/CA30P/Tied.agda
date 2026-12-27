{-# OPTIONS --safe --cubical-compatible #-}

-- A number equal to the number of rows on the first side is the first row of the other side, because numbers start at zero. Here x = false has two rows, and row 2 is the first one with x = true. Row 0 is below every boundary and still found.
-- expect: UnequalTerms
-- because: tied 2 (x , y , tt) 1 []
module CA30P.Tied where

open import Kics.Base
open import CA20C.Controls using (x ; y)
open import CA25F.Select using (selected)
open import CA30P.Controls

accepted : tied 2 (x , y , tt) 1 [] two 0 ≡ selected 2 (x , y , tt) 1 [] two 0
accepted = refl

refused : tied 2 (x , y , tt) 1 [] two 2 ≡ selected 2 (x , y , tt) 1 [] two 2
refused = refl
