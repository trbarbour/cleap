{-# OPTIONS --safe --cubical-compatible #-}

-- The left side draws y, the right side doesn't. With one index for both, y is missing on the right.
-- expect: UnequalTerms
-- because: 1 != 2 of type Nat
module CA22H.LeakingSibling where

open import Kics.Base
open import CA20C.Controls using (xyz)
open import CA22H.Index
open import CA22H.Controls

accepted : fst (leaking 2 [] (start 3 xyz []) even) ≡ left-open 2 [] (start 3 xyz []) even
accepted = refl

refused : fst (leaking 2 [] (start 3 xyz []) lopsided) ≡ left-open 2 [] (start 3 xyz []) lopsided
refused = refl
