{-# OPTIONS --safe --cubical-compatible #-}

-- The second part may begin again only from decisions that the first part kept.
-- expect: UnequalTerms
-- because: != nothing of type Maybe Bool
module CA10G.OtherStart where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Orders using (i)
open import CA9C.Cases using (coin-i)
open import CA10G.Sequence

went : Decisions
went = (i , false) ∷ []

control : Derivation went coin-i 0 ≅ Apart-from [] went coin-i 0
control = restart≅ [] went coin-i λ _ _ ()

wrong : Derivation [] coin-i 0 ≅ Apart-from went [] coin-i 0
wrong = restart≅ went [] coin-i λ _ _ e → e
