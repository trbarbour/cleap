{-# OPTIONS --safe --cubical-compatible #-}

-- A match with a constant arm isn't that constant.
-- expect: UnequalTerms
-- because: neitherᴸ s t != sucᴸ zeroᴸ of type
module CA12G.ConstantArm where

open import Kics.Base
open import Kics.Runtime
open import Kics.Types
open import CA12G.Programs

control : (s : Supply) (a b : Natᴸ) → neitherᴸ s (pairᴸ a b) ≡ sucᴸ zeroᴸ
control = λ _ _ _ → refl

wrong : (s : Supply) (t : Pairᴸ) → neitherᴸ s t ≡ sucᴸ zeroᴸ
wrong = λ _ _ → refl
