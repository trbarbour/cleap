{-# OPTIONS --safe --cubical-compatible #-}

-- A weight that depends on the solution is taken to give each prefix equally many assignments.
-- expect: UnequalTerms
-- because: 4 != 12 of type Nat
module CA26T.WeightsAlike where

open import Kics.Base
open import Kics.Bag using (each)
open import CA15C.Finite using (size)
open import CA20C.Controls using (x)
open import CA26T.Controls

accepted : size (each (under [] ((x , false) ∷ [])) λ _ → 0 ∷ 1 ∷ 2 ∷ []) ≡ size (each (under [] ((x , true) ∷ [])) λ _ → 0 ∷ 1 ∷ 2 ∷ [])
accepted = refl

refused : size (each (under [] ((x , false) ∷ [])) uneven) ≡ size (each (under [] ((x , true) ∷ [])) uneven)
refused = refl
