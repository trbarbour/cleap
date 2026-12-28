{-# OPTIONS --safe --cubical-compatible #-}

-- Equality for a tuple that isn't linked, although it weighs something. A weight of 0 is needed.
-- expect: UnequalTerms
-- because: 1 != 0 of type Nat
module CA31G.AnyWeight where

open import Kics.Base
open import CA30D.Controls using (four ; chain₄ ; single)
open import CA29D.Controls using (none)
open import CA31G.Controls
open Seen

accepted : union (seen (at-11 0) chain₄ (four single none single single)) ≡ low (seen (at-11 0) chain₄ (four single none single single))
accepted = refl

refused : union (seen (at-11 1) chain₄ (four single none single single)) ≡ low (seen (at-11 1) chain₄ (four single none single single))
refused = refl
