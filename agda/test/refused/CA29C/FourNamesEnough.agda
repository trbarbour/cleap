{-# OPTIONS --safe --cubical-compatible #-}

-- Four different names with 20 bits in common. The index looks at more bits than the list. With five it looks at fewer.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA29C.FourNamesEnough where

open import Kics.Base
open import CA14C.Program using (Keys)
open import CA29C.Controls
open import CA29C.Cost
open import Agda.Builtin.Nat using (_<_)

fewer : (n : Nat) → Keys n → Bool
fewer n ks = indexing n [] ks < listing n [] ks

accepted : fewer 5 (up-to-five 20) ≡ true
accepted = refl

refused : fewer 4 (up-to-four 20) ≡ true
refused = refl
