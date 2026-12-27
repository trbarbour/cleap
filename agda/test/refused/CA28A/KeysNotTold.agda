{-# OPTIONS --safe --cubical-compatible #-}

-- No condition for a repeated key. The conditions told must hold of the consistent rows only.
-- expect: UnequalTerms
-- because: 4 != 2 of type Nat
module CA28A.KeysNotTold where

open import Kics.Base
open import CA15A.Solve using (by-store)
open import CA15C.Finite using (size)
open import CA19B.Told using (solved)
open import CA20C.Controls using (x ; y)

accepted : size (by-store 2 []) ≡ size (solved 2 [] (x , y , tt) [])
accepted = refl

refused : size (by-store 2 []) ≡ size (solved 2 [] (x , x , tt) [])
refused = refl
