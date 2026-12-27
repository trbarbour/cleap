{-# OPTIONS --safe --cubical-compatible #-}

-- The weights of a name taken for those of its opposite. For one name that is enough to go wrong.
-- expect: UnequalTerms
-- because: 1 != 2 of type Nat
module CA30G.NotTurned where

open import Kics.Base
open import CA24K.Classes using (as-row)
open import CA27E.Controls using (one ; only-b)
open import CA30G.Controls
open import CA30G.Represent

accepted : just (unturned-by 3 1 opposite (as-row 3 1 only-b) about-a (one true)) ≡ weighs only-b by-a about-a (one true)
accepted = refl

refused : just (unturned-by 1 1 (tt , nothing) (as-row 1 1 (tt , x)) (tt , (1 , 2)) (one false)) ≡ fibre-by 1 1 (tt , nothing) (as-row 1 1 (tt , x)) (tt , (true , x)) (tt , (1 , 2)) (one false)
refused = refl
