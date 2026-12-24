{-# OPTIONS --safe --cubical-compatible #-}

-- Two parts that succeed on their own aren't an occurrence of the sequence when they
-- turned apart at a choice.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA10G.Conflict where

open import Kics.Base
open import CA9C.Cases using (coin-i)
open import CA10G.Sequence

control : Dependent [] coin-i (λ _ → coin-i) 0
control = 0 , inl refl , inl refl , tt

wrong : Dependent [] coin-i (λ _ → coin-i) 1
wrong = 0 , inl refl , inr refl , tt
