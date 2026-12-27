{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28T: a wrong row under right labels isn't honest.
-- expect: UnequalTerms
-- because: 9 != 1
module CA28T.ForgedRow where

open import Kics.Base
open import Kics.Runtime using (cut)
open import CA24H.Even using (ends; whole)
open import CA27L.Insert using (insert)
open import CA28T.Accept
open import CA28T.Safe using (Honest)

accepted : Honest (patch (adding 3 4 4) ends whole 7 (insert 1 ((2 , 1) ∷ (9 , 9) ∷ [])) cut)
accepted = refl , refl , refl
