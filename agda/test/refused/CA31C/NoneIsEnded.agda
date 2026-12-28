{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31C: that there is no witness is taken for a search that ends.
-- expect: UnequalTerms
-- because: cut != exhausted
module CA31C.NoneIsEnded where

open import Kics.Base
open import Kics.Runtime using (outcome; cut; exhausted)
open import CA31C.Controls using (says; the-route; opposite; nothing-after; gives)

neighbour : (says 9 0 [] (the-route (opposite 1)) ≡ nothing-after 4) × (gives 9 0 (opposite 2) ≡ outcome [] exhausted)
neighbour = refl , refl

claim : gives 9 0 (opposite 1) ≡ outcome [] exhausted
claim = refl
