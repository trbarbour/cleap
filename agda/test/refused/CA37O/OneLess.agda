{-# OPTIONS --safe --cubical-compatible #-}

-- Three pages, for which a program makes 16 on the way, with 15 as its largest number.
-- expect: UnequalTerms
-- because: 2 != 3 of type Nat
module CA37O.OneLess where

open import Kics.Base
open import CA33O.Controls using (always-honest)
open import CA37O.Controls
open import CA37O.Reader

pages-of : Begun → Nat
pages-of (begun x) = pages x
pages-of _         = 0

enough : pages-of (from 16 eight-times always-honest 9 9 9 3 99) ≡ 3
enough = refl

one-too-few : pages-of (from 15 eight-times always-honest 9 9 9 3 99) ≡ 3
one-too-few = refl
