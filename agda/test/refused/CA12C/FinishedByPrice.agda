{-# OPTIONS --safe --cubical-compatible #-}

-- The price of an occurrence returns it, and doesn't finish the search.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA12C.FinishedByPrice where

open import Kics.Base
open import Kics.Runtime
open import CA11E.Price
open import CA12C.Controls

accepted : Exhausted (status (search (price {v = 5} [] only-one (inl refl)) [] only-one))
accepted = tt

refused : Exhausted (status (search (price {v = 5} [] lonely (inl refl)) [] lonely))
refused = tt
