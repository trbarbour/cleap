{-# OPTIONS --safe --cubical-compatible #-}

-- One unit isn't enough for the two draws, so no row has won. With the first key taken as decided its draw is free, and two rows seem to win. With two units both counts are right.
-- expect: UnequalTerms
-- because: 2 != 0 of type Nat
module CA25F.FreeDraw where

open import Kics.Base
open import CA24L.Controls using (xy)
open import CA25F.Controls using (as-decided ; both-keys)
open import CA25F.Select

accepted : as-decided xy 2 [] both-keys false ≡ counted 2 xy 2 [] both-keys (false ∷ [])
accepted = refl

refused : as-decided xy 1 [] both-keys false ≡ counted 2 xy 1 [] both-keys (false ∷ [])
refused = refl
