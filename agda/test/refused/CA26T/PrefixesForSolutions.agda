{-# OPTIONS --safe --cubical-compatible #-}

-- The number of possible prefixes is taken for the number of solutions, before all keys are paid.
-- expect: UnequalTerms
-- because: 2 != 4 of type Nat
module CA26T.PrefixesForSolutions where

open import Kics.Base
open import CA15C.Finite using (size)
open import CA20C.Controls using (xyz)
open import CA25D.Direct using (solutions)
open import CA26T.Controls
open import CA26T.Prefixes

accepted : size (possible 3 xyz both-equal 3 []) ≡ solutions 3 [] xyz both-equal
accepted = refl

refused : size (possible 3 xyz both-equal 1 []) ≡ solutions 3 [] xyz both-equal
refused = refl
