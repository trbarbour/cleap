{-# OPTIONS --safe --cubical-compatible #-}

-- Two parts that turned apart at one key make no occurrence, though both have a price.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA12C.ConflictingParts where

open import Kics.Base
open import Kics.Runtime
open import CA10G.Sequence
open import CA12C.Controls

accepted : Dependent [] (coin i) (λ _ → coin i) 0
accepted = 0 , inl refl , inl refl , tt

refused : Dependent [] (coin i) opposite 1
refused = 0 , inl refl , inr refl , tt
