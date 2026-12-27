{-# OPTIONS --safe --cubical-compatible #-}

-- "a or b" leaves equally many rows after either bit of a.
-- expect: UnequalTerms
-- because: 2 != 4 of type Nat
module CA26T.DisjunctionAlike where

open import Kics.Base
open import CA15C.Finite using (size)
open import CA20C.Controls using (x ; xyz)
open import CA26T.Controls
open import CA26T.Paid using (fitting-with)

accepted : size (fitting-with 3 ((x , false) ∷ []) xyz λ _ → true) ≡ size (fitting-with 3 ((x , true) ∷ []) xyz λ _ → true)
accepted = refl

refused : size (fitting-with 3 ((x , false) ∷ []) xyz either) ≡ size (fitting-with 3 ((x , true) ∷ []) xyz either)
refused = refl
