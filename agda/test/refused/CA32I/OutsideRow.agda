{-# OPTIONS --safe --cubical-compatible #-}

-- A block of one name that shows its second position. No plan can say that, and so none has to be refused later.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA32I.OutsideRow where

open import Kics.Base
open import CA14C.Program using (var)
open import CA29C.Controls using (one)
open import CA32I.Saved

accepted : Code
accepted = block 1 (one , tt) [] (var (inl tt) ∷ [])

refused : Code
refused = block 1 (one , tt) [] (var (inr tt) ∷ [])
