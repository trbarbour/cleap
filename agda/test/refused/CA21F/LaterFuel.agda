{-# OPTIONS --safe --cubical-compatible #-}

-- With one unit the wrong split of the review's example is not paid for, and the lists are equal. With two it is.
-- expect: UnequalTerms
-- because: by-path 3 xyz [] (ends 2 [] (tree three)) ≡ assignments 3 xyz []
module CA21F.LaterFuel where

open import Kics.Base
open import CA19B.Plan using (tree)
open import CA20C.Ends using (ends)
open import CA20C.Order using (by-path ; assignments)
open import CA20C.Controls using (xyz ; three)

accepted : by-path 3 xyz [] (ends 1 [] (tree three)) ≡ assignments 3 xyz []
accepted = refl

refused : by-path 3 xyz [] (ends 2 [] (tree three)) ≡ assignments 3 xyz []
refused = refl
