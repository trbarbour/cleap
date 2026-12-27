{-# OPTIONS --safe --cubical-compatible #-}

-- A cut is said to vanish without credit.
-- expect: UnequalTerms
-- because: cut != exhausted
module CA29N.CutForgotten where

open import Kics.Base
open import Kics.Runtime using (cut ; exhausted)
open import CA13A.Stream using (done)
open import CA25P.Controls using (one-two ; five-six)
open import CA28M.Client using (results)
open import CA29N.Controls using (asking)

accepted : results (asking 0 1 [] one-two five-six) ≡ done cut
accepted = refl

refused : results (asking 0 1 [] one-two five-six) ≡ done exhausted
refused = refl
