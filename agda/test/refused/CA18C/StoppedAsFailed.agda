{-# OPTIONS --safe --cubical-compatible #-}

-- No row is delivered for a stopped path, as for a failure. More fuel shows that it isn't one.
-- expect: UnequalTerms
-- because: stop != failing of type Kind
module CA18C.StoppedAsFailed where

open import Kics.Base
open import Kics.Bag using (each)
open import CA15D.Rows using (map)
open import CA18C.Spec
open import CA18C.Regions
open import CA18C.Whole
open import CA18C.Controls

accepted : each (start-account 0 again) (tagged-rows 3 1) ≡ []
accepted = refl

refused : map kind (start-account 0 again) ≡ (⟪ — , — , — ⟫ , failing) ∷ []
refused = refl
