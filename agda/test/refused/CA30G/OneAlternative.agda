{-# OPTIONS --safe --cubical-compatible #-}

-- Only the weight for `true` is carried over to the opposite name, and the one for `false` stays.
-- expect: UnequalTerms
-- because: 22 != 11 of type Nat
module CA30G.OneAlternative where

open import Kics.Base
open import CA27E.Controls using (one ; only-b)
open import CA30G.Controls
open import CA30G.Represent

accepted : weighs only-b by-b half-turned (one false) ≡ weighs only-b by-a about-a (one false)
accepted = refl

refused : weighs only-b by-b half-turned (one true) ≡ weighs only-b by-a about-a (one true)
refused = refl
