{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34F: the inequality needs a tuple that all four show. For 0 it is false.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA34F.NothingShared where

open import Kics.Base
open import CA33E.Controls using (each-three)
open import CA33E.Tight using (counted)
open import CA34F.Filter
open import CA34F.Right

accepted : Holds 1 (tests (counted each-three))
accepted = tt , tt , tt , tt , tt , tt , tt

refused : Holds 0 (tests (counted each-three))
refused = tt , tt , tt , tt , tt , tt , tt
