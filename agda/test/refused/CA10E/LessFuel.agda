{-# OPTIONS --safe --cubical-compatible #-}

-- Positions go to more fuel, and not to less: 0 was found at 2 and isn't at 1.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA10E.LessFuel where

open import Kics.Base
open import Kics.Runtime
open import CA10E.Fuel
open import CA10E.Controls using (late-left)

accepted : 2 ∈ answers (search 2 [] late-left)
accepted = More.extend [] late-left 1 2 tt (inl refl)

refused : 0 ∈ answers (search 1 [] late-left)
refused = More.extend [] late-left 2 1 tt (inl refl)
