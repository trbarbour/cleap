{-# OPTIONS --safe --cubical-compatible #-}

-- At budget 0 an answer is missed. Its path can't pass as one that fails.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA12B.SuccessIsNoFailure where

open import Kics.Base
open import CA12B.Paths
open import CA12B.Controls using (beside)

accepted : Fails (end [] beside (inr (inl tt)))
accepted = tt

refused : Fails (end [] beside (inl tt))
refused = tt
