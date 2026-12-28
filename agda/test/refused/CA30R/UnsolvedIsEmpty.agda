{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30R: a pair that isn't solved can't count as empty for the lower limit. The two blocks
-- are equal and share two tuples. The smaller one of their numbers, 2, is high enough.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA30R.UnsolvedIsEmpty where

open import Kics.Base
open import CA29D.Controls using (x-true)
open import CA30R.Ledger
open import CA30R.Right using (module OfBlocks)

accepted : OfBlocks.Fits ((tt , x-true) , x-true) (inr (inl tt)) (inl tt) (cell 0 2 [])
accepted = tt , tt , tt

wrong : OfBlocks.Fits ((tt , x-true) , x-true) (inr (inl tt)) (inl tt) (cell 0 0 [])
wrong = tt , tt , tt
