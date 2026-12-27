{-# OPTIONS --safe --cubical-compatible #-}

-- One name selected twice can't show two bits. The extension is a row, but not of this tuple.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA27E.ImpossibleTuple where

open import Kics.Base
open import CA21J.Tuples using (picked)
open import CA24K.Controls using (b ; ⟪_,_⟫)
open import CA27E.Controls

accepted : picked 3 2 ⟪ b , b ⟫ (extend ⟪ b , b ⟫ ((tt , true) , true) ((tt , true) , true)) ≡ ((tt , true) , true)
accepted = refl

refused : picked 3 2 ⟪ b , b ⟫ (extend ⟪ b , b ⟫ ((tt , true) , false) ((tt , true) , true)) ≡ ((tt , true) , false)
refused = refl
