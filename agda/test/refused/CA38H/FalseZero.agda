{-# OPTIONS --safe --cubical-compatible #-}

-- The claim that an answer 0 is right without a proof, here for two blocks that both show v
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA38H.FalseZero where

open import Kics.Base
open import CA38H.View
open import CA38H.ViewRight

shown : Nat → ⊤ → Bool
shown _ _ = true

nobody : Nat → ⊤ → Bool
nobody _ _ = false

accepted : Right.Right-answer nobody (two 0 1 , 0)
accepted = λ v ()

refused-one : Right.Right-answer shown (two 0 1 , 0)
refused-one = λ v _ _ → tt
