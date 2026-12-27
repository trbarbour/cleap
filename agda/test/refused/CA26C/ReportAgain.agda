{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26C: a client that makes its report again is claimed to stay within the ordinary
-- search.
-- expect: UnequalTerms
-- because: ⊤ !=
module CA26C.ReportAgain where

open import Kics.Base
open import Kics.Runtime using (_≤_)
open import CA19F.Package using (route; tree)
open import CA20F.Controls using (four)
open import CA20F.Queries using (carried-offer)
open import CA20F.Use using (none)
open import CA24M.Settle using (as-20F)
open import CA26C.Controls
open import CA26C.Lists
open import CA26C.Right

accepted : (length (first-of 2 (as-20F none) (four 0 0 2 0)) + length (second-of 2 (as-20F none) (four 0 0 2 0))) ≤ 7
accepted = tt

wrong : length (asked-anew 99 2 (as-20F none) (route carried-offer [] (four 0 0 2 0)) (tree carried-offer [] (four 0 0 2 0))) ≤ 7
wrong = tt
