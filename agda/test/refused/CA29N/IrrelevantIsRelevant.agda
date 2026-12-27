{-# OPTIONS --safe --cubical-compatible #-}

-- A key that the second tree doesn't have is said to end the scope of a record.
-- expect: UnequalTerms
-- because: true != false of type Bool
module CA29N.IrrelevantIsRelevant where

open import Kics.Base
open import Kics.Runtime
open import CA28M.Controls using (b ; c)
open import CA29N.Controls using (above)
open import CA29N.Kept

record-below : ID → Bool
record-below i = by (in-scope-of (enter i false above))
  where
  by : {A : Set} → Maybe A → Bool
  by (just _) = true
  by nothing  = false

accepted : record-below b ≡ false
accepted = refl

refused : record-below c ≡ false
refused = refl
