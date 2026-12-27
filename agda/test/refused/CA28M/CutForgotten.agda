{-# OPTIONS --safe --cubical-compatible #-}

-- A cut is said to vanish when the budget is used up.
-- expect: UnequalTerms
-- because: cut != exhausted
module CA28M.CutForgotten where

open import Kics.Base
open import Kics.Runtime using (cut ; exhausted)
open import CA25P.Controls using (one-two ; five-six)
open import CA13A.Stream using (done)
open import CA28M.Client
open import CA28M.Controls

accepted : results (paying 0 1 one-two five-six) ≡ done cut
accepted = refl

refused : results (paying 0 1 one-two five-six) ≡ done exhausted
refused = refl
