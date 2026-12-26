{-# OPTIONS --safe --cubical-compatible #-}

-- The rows of the halted end don't go to the end beside it.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA21H.RowsMoved where

open import Kics.Base
open import Kics.Bag using (each)
open import Kics.Runtime
open import CA18D.Word using (length)
open import CA19B.Plan using (tree)
open import CA19B.Words using (stopped)
open import CA21H.Refine
open import CA21H.Controls

accepted : rows-of (halt ∷ []) ≡ rows-of (go-on 1 halt)
accepted = refl

refused : rows-of (halt ∷ []) ≡ rows-of ((x₁ , ended (just 3)) ∷ [])
refused = refl
