{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32E: the first two blocks of the path have the sums 0 to 1 and 1 to 2. These touch, and
-- the blocks share one row. So the pair has no proof of being empty, and no zero in the ledger.
-- expect: UnequalTerms
-- because: 1 != 0 of type Nat
module CA32E.Touching where

open import Kics.Base
open import CA27F.Union using (joint ; tuples)
open import CA30E.Grow using (each)
open import CA31P.Controls using (path ; a ; b ; c)
open import CA32E.Right using (Empty)

accepted : Empty joint tuples path (each tuples path) ((a , c) ∷ [])
accepted = refl , tt

refused : Empty joint tuples path (each tuples path) ((a , b) ∷ [])
refused = refl , tt
