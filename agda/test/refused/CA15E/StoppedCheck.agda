{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA15E: a check that stopped at its budget has refuted nothing. The constraint that
-- it still owes would have done so here. In `stopped-loop` it wouldn't.
-- expect: UnequalTerms
-- because: open-as
module CA15E.StoppedCheck where

open import Kics.Base
open import CA13H.Language
open import CA15E.Prune
open import CA15E.Controls

cs : Problem 3
cs = x ≐ y ∷ y ≐ z ∷ x ≢ z ∷ []

accepted : check 3 3 (nothing-known 3) cs ≡ refuted
accepted = refl

wrong : check 3 2 (nothing-known 3) cs ≡ refuted
wrong = refl
