{-# OPTIONS --safe --cubical-compatible #-}

-- A reader that has kept the left-first order has the right type and is one to one. It gives the other occurrence.
-- expect: UnequalTerms
-- because: inr refl !=
module CA10B.CrossedReader where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import CA10B.Reader
open import CA10B.Mirror
open import CA10B.Examples using (twice)
open import CA10B.Controls

accepted : readᴿ 1 [] twice (to (mirror 1 [] twice) (inl refl)) ≡ sound {v = 0} 1 [] twice (inl refl)
accepted = refl

refused : crossed (to (mirror 1 [] twice) (inl refl)) ≡ sound {v = 0} 1 [] twice (inl refl)
refused = refl
