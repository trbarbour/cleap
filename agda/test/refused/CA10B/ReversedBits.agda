{-# OPTIONS --safe --cubical-compatible #-}

-- A provider that writes the bits the wrong way round fails on labelled leaves. On the numbers alone its bag survives (CA10B.Controls).
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA10B.ReversedBits where

open import Kics.Base
open import Kics.Runtime
open import CA10B.Provider
open import CA10B.Controls

accepted : answers (searchᴿ 1 [] ways) ≡ (true , true) ∷ (false , false) ∷ []
accepted = refl

refused : answers (search¹ 1 [] ways) ≡ (true , true) ∷ (false , false) ∷ []
refused = refl
