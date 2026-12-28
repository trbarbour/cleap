{-# OPTIONS --safe --cubical-compatible #-}

-- The name c stands for the class of a and b.
-- expect: UnequalTerms
-- because: nothing != just 11 of type Maybe Nat
module CA30G.OtherClass where

open import Kics.Base
open import CA24K.Controls using (c)
open import CA27E.Controls using (one ; only-b)
open import CA30G.Controls
open import CA30G.Represent

accepted : weighs only-b by-not-b about-a (one true) ≡ just 11
accepted = refl

refused : weighs only-b ((tt , (false , c)) , (false , c)) about-a (one true) ≡ just 11
refused = refl
