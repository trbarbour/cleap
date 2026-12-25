{-# OPTIONS --safe --cubical-compatible #-}

-- The first bit drawn is the oldest unknown. Read as the newest, it has another value.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA15A.YoungestFirst where

open import Kics.Base
open import CA14C.Program
import CA13H.Language as S
open import CA15A.Translate

β : Bits 2
β = true , false , tt

accepted : S.look 2 (aged 2 β) (age 2 (inl tt)) ≡ look 2 β (inl tt)
accepted = refl

refused : S.look 2 (aged 2 β) (inl tt) ≡ look 2 β (inl tt)
refused = refl
