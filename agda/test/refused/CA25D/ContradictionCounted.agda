{-# OPTIONS --safe --cubical-compatible #-}

-- A contradiction has no free position either, and no solution.
-- expect: UnequalTerms
-- because: 0 != 1 of type Nat
module CA25D.ContradictionCounted where

open import Kics.Base
open import CA20C.Controls using (xyz)
open import CA25D.Direct
open import CA25D.Controls

accepted : solutions 3 [] xyz odd ≡ 0
accepted = refl

refused : solutions 3 [] xyz odd ≡ 1
refused = refl
