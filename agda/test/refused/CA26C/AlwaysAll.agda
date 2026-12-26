{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26C: the two questions are claimed to visit all that the ordinary search visits,
-- though the evidence has decided the status.
-- expect: UnequalTerms
-- because: unknown
module CA26C.AlwaysAll where

open import Kics.Base
open import CA19F.Package using (tree)
open import CA20F.Controls using (four)
open import CA20F.Judge using (no-evidence; too-little-fuel)
open import CA20F.Queries using (carried-offer)
open import CA20F.Use using (none; the-sum's)
open import CA24M.Settle using (as-20F)
open import CA26C.Controls
open import CA26C.Lists
open import CA26C.Right
open import CA26C.Visits

accepted : (first-of 2 (as-20F none) (four 0 0 2 0) ++ second-of 2 (as-20F none) (four 0 0 2 0)) ~ visited 2 [] (tree carried-offer [] (four 0 0 2 0))
accepted = splits 99 2 (as-20F none) carried-offer [] (four 0 0 2 0) no-evidence refl refl

wrong : (first-of 2 (as-20F the-sum's) (four 0 0 2 0) ++ second-of 2 (as-20F the-sum's) (four 0 0 2 0)) ~ visited 2 [] (tree carried-offer [] (four 0 0 2 0))
wrong = splits 99 2 (as-20F the-sum's) carried-offer [] (four 0 0 2 0) too-little-fuel refl refl
