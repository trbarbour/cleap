{-# OPTIONS --safe --cubical-compatible #-}

-- The index of a state that was kept on the left, for the decisions of the right side.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA31I.KeptIndex where

open import Kics.Base
open import CA29C.Controls using (one)
open import CA30I.Known
open import CA31I.Controls
open import CA31I.Exact

accepted : Kept ((one , true) ∷ [])
accepted = index-of on-the-right

refused : Kept ((one , true) ∷ [])
refused = index-of on-the-left
