{-# OPTIONS --safe --cubical-compatible #-}

-- The index of one side of a split on the other side. The decisions are in the type, so it doesn't fit.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA30I.StaleIndex where

open import Kics.Base
open import CA29C.Controls using (one)
open import CA30I.Controls
open import CA30I.Known

accepted : Kept ((one , true) ∷ [])
accepted = true-side

refused : Kept ((one , true) ∷ [])
refused = false-side
