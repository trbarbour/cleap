{-# OPTIONS --safe --cubical-compatible #-}

-- The way through an arm must be one through the arm that ITS head selects.
-- expect: UnequalTerms
-- because: != nothing of type (Maybe Natᴸ)
module CA11G.OtherArm where

open import Kics.Base
open import Kics.Types
open import CA10G.Sequence using (Dependent)
open import CA11G.Cases using (scrutinee-of-self; after-self)

control : Dependent [] scrutinee-of-self after-self 1
control = just zeroᴸ , inr refl , inr refl , tt

wrong : Dependent [] scrutinee-of-self after-self 1
wrong = nothing , inr refl , inl refl , tt
