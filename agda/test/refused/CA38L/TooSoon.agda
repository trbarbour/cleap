{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38L: the test has no number while one triple is missing.
-- expect: UnequalTerms
-- because: nothing != just 8 of type Maybe Nat
module CA38L.TooSoon where

open import Kics.Base
open import CA36H.Carried using (glance)
open import CA38L.Controls

accepted : Shown.number (Told.after ((7 , glance) ∷ (1 , glance) ∷ [])) ≡ just 8
accepted = refl

refused : Shown.number (Told.after ((7 , glance) ∷ [])) ≡ just 8
refused = refl
