{-# OPTIONS --safe --cubical-compatible #-}

-- New results behind the old ones are in another order than those of a fresh search.
-- expect: UnequalTerms
-- because: 3 != 1 of type Nat
module CA21H.BehindAll where

open import Kics.Base
open import Kics.Bag using (each)
open import Kics.Runtime
open import CA18D.Word using (length)
open import CA19B.Plan using (tree)
open import CA19B.Words using (stopped)
open import CA21H.Refine
open import CA21H.Controls

accepted : answers (outcome-of-ends (refine 1 (rich 1 [] before-success))) ≡ answers (search 2 [] before-success)
accepted = refl

refused : answers (outcome-of-ends (finished-first 1 (rich 1 [] before-success))) ≡ answers (search 2 [] before-success)
refused = refl
