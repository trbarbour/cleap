{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22L: one test instead of one for each skipped subtree, for a list that has a key
-- four times. The price falls by four with one decision, so the tests don't agree.
-- expect: UnequalTerms
-- because: false != true
module CA22L.RepeatedKeys where

open import Kics.Base
open import CA15E.Prune using (skipped)
open import CA20F.Support using (support)
open import CA20F.Judge using (all-end)
open import CA20F.Use using (report-on)
open import CA20F.Controls using (weighed-at)
open import CA22L.Judge
open import CA22L.Controls using (each-place)

accepted : has-fuel (just (support (weighed-at 1 4))) 1 ≡ all-end (just (support (weighed-at 1 4))) (skipped (report-on 99 1 4 (weighed-at 1 4)))
accepted = refl

wrong : has-fuel (just each-place) 1 ≡ all-end (just each-place) (skipped (report-on 99 1 4 (weighed-at 1 4)))
wrong = refl
