{-# OPTIONS --safe --cubical-compatible #-}

-- The last saved reply of a batch for one plan, for the question about another plan.
-- expect: UnequalTerms
-- because: Saved eight-of-deep
module CA31J.OtherQuestion where

open import Kics.Base
open import CA30J.Controls using (eight-of-deep ; eight-of-all)
open import CA30J.Tied
open import CA31J.Batch

accepted : Saved eight-of-deep
accepted = last (each-of short (1 ∷ 2 ∷ []) (begin eight-of-deep 0))

refused : Saved eight-of-all
refused = last (each-of short (1 ∷ 2 ∷ []) (begin eight-of-deep 0))
