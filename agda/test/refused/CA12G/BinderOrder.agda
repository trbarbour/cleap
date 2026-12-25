{-# OPTIONS --safe --cubical-compatible #-}

-- The first field is the older variable.
-- expect: UnequalTerms
-- because: a != b of type
module CA12G.BinderOrder where

open import Kics.Base
open import Kics.Runtime using (Supply)
open import Meaning.Demand using (∅; nat; here; there)
open import Link.Read using (valueᴸ)
open import CA12G.Pair
open import CA12G.Programs

control : (s : Supply) → Unfoldsᴾ {∅} {nat} (λ t _ → onlyFirstᴸ s t) (valueᴸ (there here))
control s = record { at-pair = λ _ _ _ → refl ; at-choice = λ _ _ _ _ → refl ; at-fail = λ _ → refl }

wrong : (s : Supply) → Unfoldsᴾ {∅} {nat} (λ t _ → onlyFirstᴸ s t) (valueᴸ here)
wrong s = record { at-pair = λ _ _ _ → refl ; at-choice = λ _ _ _ _ → refl ; at-fail = λ _ → refl }
