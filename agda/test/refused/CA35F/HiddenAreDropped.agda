{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35F: opposite leaves two bits of its three positions, and the hidden name isn't a third one.
-- expect: UnequalTerms
-- because: 4 != 8 of type Nat
module CA35F.HiddenAreDropped where

open import Kics.Base
open import CA35F.Controls
open import CA35F.Solved

accepted : number-of (three-of anything opposite anything) ≡ 4
accepted = refl

refused : number-of (three-of anything opposite anything) ≡ 8
refused = refl
