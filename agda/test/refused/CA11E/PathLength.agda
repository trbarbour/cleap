{-# OPTIONS --safe --cubical-compatible #-}

-- The price counts the choices that were open. A path has more where a choice is met again.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA11E.PathLength where

open import Kics.Base
open import Kics.Runtime
open import CA11E.Price
open import CA11E.Controls using (again; depth)

accepted : price {v = 0} [] again (inl refl) ≤ 1
accepted = tt

refused : depth {v = 0} [] again (inl refl) ≤ 1
refused = tt
