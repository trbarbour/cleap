{-# OPTIONS --safe --cubical-compatible #-}

-- The list isn't as long as the universe, so nothing follows about more fuel.
-- expect: UnequalTerms
-- because: 1 != 2 of type Nat
module CA23S.NotYetFull where

open import Kics.Base
open import CA20E.Controls using (key ; key-distinct)
open import CA21J.Controls using (just-x ; just-which ; cut-left)
open import CA23S.Controls
open import CA23S.Exact

accepted : (g : Nat) → seen-tuples (1 + g) just-x [] cut-left ≡ seen-tuples 1 just-x [] cut-left
accepted = saturated-stays 2 1 1 key key-distinct just-x [] cut-left 1 refl

refused : (g : Nat) → seen-tuples (1 + g) just-which [] cut-left ≡ seen-tuples 1 just-which [] cut-left
refused = saturated-stays 2 1 1 key key-distinct just-which [] cut-left 1 refl
