{-# OPTIONS --safe --cubical-compatible #-}

-- The second part must belong to the computation that ITS intermediate value selects.
-- expect: UnequalTerms
-- because: 5 != 0 of type Nat
module CA10G.AnotherValue where

open import Kics.Base
open import CA9C.Cases using (coin-i)
open import CA10G.Sequence
open import CA10G.Cases using (select)

control : Dependent [] coin-i select 0
control = 0 , inl refl , inl refl , tt

wrong : Dependent [] coin-i select 0
wrong = 1 , inr refl , refl , tt
