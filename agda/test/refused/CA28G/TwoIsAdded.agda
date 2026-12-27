{-# OPTIONS --safe --cubical-compatible #-}

-- The result is added to itself, and not 2 to the result.
-- expect: UnequalTerms
-- because: 5 != 4 of type Nat
module CA28G.TwoIsAdded where

open import Kics.Base
open import CA15B.Count using (twice^)
open import CA28G.Once
open import CA28G.Controls

accepted : power-of 2 ≡ twice^ 2
accepted = refl

refused : adds-two 2 ≡ twice^ 2
refused = refl
