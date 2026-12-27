{-# OPTIONS --safe --cubical-compatible #-}

-- One factor for each coordinate. A position that is selected twice would count twice.
-- expect: UnequalTerms
-- because: 132 != 528 of type Nat
module CA29F.CountedTwice where

open import Kics.Base
open import Agda.Builtin.Nat using (_*_)
open import CA24K.Controls using (b ; ⟪_,_⟫)
open import CA27E.Controls using (one ; only-b)
open import CA29F.Controls

accepted : weighs ⟪ b , b ⟫ [] ((tt , true) , true) ≡ weighs only-b [] (one true)
accepted = refl

refused : weighs ⟪ b , b ⟫ [] ((tt , true) , true) ≡ just for-each-coordinate
refused = refl
