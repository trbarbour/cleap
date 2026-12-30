{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35F: a solved triple goes with the block that is not in it. With one of its own blocks it gives the number of the triple, and not of all four.
-- expect: UnequalTerms
-- because: 1 != 0 of type Nat
module CA35F.OtherBlock where

open import Kics.Base
open import CA13H.Language using (_≐_)
open import CA35F.Controls
open import CA35F.Solved

accepted : with-solved (three-of (third-is true) opposite (with-hidden (n₁ ≐ n₂ ∷ []))) (third-is false) ≡ 0
accepted = refl

refused : with-solved (three-of (third-is true) opposite (with-hidden (n₁ ≐ n₂ ∷ []))) (third-is true) ≡ 0
refused = refl
