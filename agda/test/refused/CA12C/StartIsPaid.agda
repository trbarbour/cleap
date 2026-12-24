{-# OPTIONS --safe --cubical-compatible #-}

-- A key that the start had decided isn't in the support, also if the start holds it twice.
-- expect: UnequalTerms
-- because: [] != i ∷ []
module CA12C.StartIsPaid where

open import Kics.Base
open import Kics.Runtime
open import CA12C.Support
open import CA12C.Controls

accepted : support {v = 0} [] (coin i) (inl refl) ≡ i ∷ []
accepted = refl

refused : support {v = 0} shadowed (coin i) refl ≡ i ∷ []
refused = refl
