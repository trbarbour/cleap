{-# OPTIONS --safe --cubical-compatible #-}

-- The credit of a trace with answers at once, offered for a silent one.
-- expect: UnequalTerms
-- because: 24 != 18 of type Nat
module CA35M.SparseAsDense where

open import Kics.Base
open import CA35M.Traces
open import CA35M.Last using (silent)
open import CA35M.Controls

dense : replay-for 8 early-dense (one-each 3) ≡ 18
dense = refl

sparse : replay-for 8 (silent 10) (one-each 3) ≡ 18
sparse = refl
