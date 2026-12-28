{-# OPTIONS --safe --cubical-compatible #-}

-- A sign that isn't followed does no harm to a hidden class, so it does none to a seen one.
-- expect: UnequalTerms
-- because: 15 != 18 of type Nat
module CA30G.HiddenLikeSeen where

open import Kics.Base
open import CA24K.Controls using (c)
open import CA27E.Controls using (one ; only-b)
open import CA30G.Controls
open import CA30G.Represent

accepted : weighs only-b by-not-c about-a (one true) ≡ weighs only-b by-a about-a (one true)
accepted = refl

refused : weighs (tt , c) by-not-c about-a (one true) ≡ weighs (tt , c) by-a about-a (one true)
refused = refl
