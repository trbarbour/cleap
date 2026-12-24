{-# OPTIONS --safe --cubical-compatible #-}

-- A price belongs to the decisions that the search starts from.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA11E.OtherStart where

open import Kics.Base
open import Kics.Runtime
open import CA11E.Price
open import CA11E.Controls using (a; again)

accepted : price {v = 0} ((a , false) ∷ []) again refl ≤ 0
accepted = tt

refused : price {v = 0} [] again (inl refl) ≤ 0
refused = tt
