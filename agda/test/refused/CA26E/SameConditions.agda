{-# OPTIONS --safe --cubical-compatible #-}

-- The conditions are other ones than CA19B's first ones, as soon as a key has three places. Only their models are the same.
-- expect: UnequalTerms
-- because: 3 != 2 of type Nat
module CA26E.SameConditions where

open import Kics.Base
open import CA15C.Finite using (size)
open import CA26E.Pairs using (told)
open import CA20C.Controls using (x)
open import CA26E.Linked

accepted : size (told 2 [] (x , x , tt)) ≡ size (linked 2 [] (x , x , tt))
accepted = refl

refused : size (told 3 [] (x , x , x , tt)) ≡ size (linked 3 [] (x , x , x , tt))
refused = refl
