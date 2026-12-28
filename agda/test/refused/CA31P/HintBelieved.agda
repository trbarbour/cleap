{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31P: the first and the last block of the path share nothing, whatever the caller thinks. A
-- ledger that has the hint's best case as their low number isn't right.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA31P.HintBelieved where

open import Kics.Base
open import CA30R.Ledger using (cell)
open import CA30R.Right using (module OfBlocks)
open import CA31P.Controls using (path ; a ; c)

accepted : OfBlocks.Fits path a c (cell 0 0 [])
accepted = tt , tt , tt

wrong : OfBlocks.Fits path a c (cell 2 2 [])
wrong = tt , tt , tt
