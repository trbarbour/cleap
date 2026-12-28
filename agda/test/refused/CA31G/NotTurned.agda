{-# OPTIONS --safe --cubical-compatible #-}

-- The opposite name for a class, with its pair as it was. The pair has to be turned.
-- expect: UnequalTerms
-- because: 1 != 2 of type Nat
module CA31G.NotTurned where

open import Kics.Base
open import CA27E.Controls using (one)
open import CA31G.Combine using (gives)
open import CA31G.Controls

accepted : gives by-a (one false) ≡ gives by-b (one false)
accepted = refl

refused : gives wrong-side (one true) ≡ gives by-b (one true)
refused = refl
