{-# OPTIONS --safe --cubical-compatible #-}

-- The first side may be made once, but the second one isn't the paths that are left. A path that didn't draw the key has half of its rows on each side. Here no path draws y, so nothing would be left for y = true, and row 1 is lost. If every path draws the key, it is right.
-- expect: UnequalTerms
-- because: parted 2 (x , y , tt) 1 []
module CA30P.Parted where

open import Kics.Base
open import CA20C.Controls using (x ; y)
open import CA25F.Select using (selected)
open import CA30P.Controls

accepted : parted 1 (x , tt) 1 [] two 1 ≡ selected 1 (x , tt) 1 [] two 1
accepted = refl

refused : parted 2 (x , y , tt) 1 [] two 1 ≡ selected 2 (x , y , tt) 1 [] two 1
refused = refl
