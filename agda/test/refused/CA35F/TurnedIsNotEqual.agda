{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35F: the first two positions of the triple are kept as one free bit and the same bit turned round. A fourth block that says they are equal shows nothing of it.
-- expect: UnequalTerms
-- because: 0 != 4 of type Nat
module CA35F.TurnedIsNotEqual where

open import Kics.Base
open import CA13H.Language using (_≐_ ; _≢_)
open import CA35F.Controls
open import CA35F.Solved

accepted : with-solved (three-of anything opposite anything) (with-hidden (n₂ ≢ n₃ ∷ [])) ≡ 4
accepted = refl

refused : with-solved (three-of anything opposite anything) (with-hidden (n₂ ≐ n₃ ∷ [])) ≡ 4
refused = refl
