{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19G: the range that was found for one branch isn't good for its sibling.
-- expect: UnequalTerms
-- because: when checking that the expression refl has type
module CA19G.StaleRange where

open import Kics.Base
open import Kics.Runtime using (exhausted)
open import CA18B.Payment using (keys-of)
open import CA19G.Tools
open import CA19G.Payment
open import CA19G.Controls

accepted : asked false true 2 2 1 99 3 ≡ asked false false 2 2 1 99 3
accepted = refl

wrong : asked-with 2 2 1 99 3 (keys-of 2 1) (stale-tools 2 2 1 (keys-of 2 1)) ≡ asked false false 2 2 1 99 3
wrong = refl
