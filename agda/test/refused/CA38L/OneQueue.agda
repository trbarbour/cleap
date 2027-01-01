{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38L: with only one region, what its queue says isn't published by CA37S or with the test that is carried along.
-- expect: UnequalTerms
-- because: 3 != 2 of type Nat
module CA38L.OneQueue where

open import Kics.Base
open import CA30R.Ledger using (from-to)
open import CA36H.Carried using (glance)
open import CA38L.Controls

accepted : Shown.by-sum (Alike.after ((1 , glance) ∷ [])) ≡ from-to 1 2
accepted = refl

refused : Shown.so-far (Alike.after ((1 , glance) ∷ [])) ≡ from-to 1 2
refused = refl
