{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31F: the first block lies in the second, which shares one tuple with the third. That says
-- nothing of the first and the third, and a ledger with that low number isn't right.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA31F.OtherWay where

open import Kics.Base
open import CA30R.Ledger using (cell)
open import CA30R.Right using (module OfBlocks)
open import CA31F.Controls using (inside ; a ; b ; c)

accepted : OfBlocks.Fits inside b c (cell 1 1 [])
accepted = tt , tt , tt

wrong : OfBlocks.Fits inside a c (cell 1 1 [])
wrong = tt , tt , tt
