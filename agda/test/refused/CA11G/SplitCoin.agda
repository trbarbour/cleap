{-# OPTIONS --safe --cubical-compatible #-}

-- The arm reads the matched coin again, so it can't see another side of it.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA11G.SplitCoin where

open import Kics.Base
open import CA10G.Sequence using (Dependent)
open import CA11G.Cases using (scrutinee-of-self; after-self)

control : Dependent [] scrutinee-of-self after-self 1
control = nothing , inl refl , inl refl , tt

wrong : Dependent [] scrutinee-of-self after-self 1
wrong = nothing , inl refl , inr (inr refl) , tt
