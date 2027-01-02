{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38L: the test doesn't wait any longer for the pair that turned out to be empty and split the region.
-- expect: UnequalTerms
-- because: 1 != 2 of type Nat
module CA38L.BridgeMissed where

open import Kics.Base
open import CA36H.Carried using (glance)
open import CA38L.Controls

accepted : Shown.owed (Four.after ((4 , glance) ∷ [])) ≡ 2
accepted = refl

refused : Shown.owed (Four.after ((4 , glance) ∷ (1 , glance) ∷ [])) ≡ 2
refused = refl
