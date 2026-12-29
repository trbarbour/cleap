{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34E: the bound for a block's own tuples needs an element in two other triples.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA34E.NoSecondTriple where

open import Kics.Base
open import CA13D.Arithmetic using (_≤ᵇ_)
open import CA27F.Union using (Block)
open import CA29D.Forest using (Family)
open import CA31D.Controls using (odd-sum)
open import CA33E.Interval
open import CA34E.Controls
open import CA34E.Right

holds : {j : Nat} → Family (Block j) 4 → Bool
holds as = ((wx + (wy + wz)) + wxy) ≤ᵇ (w + (wxy + (wxz + wyz)))
  where open Proper (numbers-of as)

accepted : holds odd-sum ≡ true
accepted = refl

refused : holds three-alike ≡ true
refused = refl
