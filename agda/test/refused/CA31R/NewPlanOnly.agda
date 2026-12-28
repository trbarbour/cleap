{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31R: the plan is made again for each ledger, and a new plan can have a worse upper limit.
-- So the limits of the newest plan alone aren't nested. The best ones so far have to be kept.
-- expect: UnequalTerms
-- because: 16 != 15 of type Nat
module CA31R.NewPlanOnly where

open import Kics.Base
open import CA27F.Union using (tuples)
open import CA30E.Grow using (each)
open import CA30R.Ledger using (from-to)
open import CA31R.Controls
open import CA31R.Tight
open Of replanned three-first every-solve

accepted : best (fst (resume 6 start)) ≡ from-to 14 15
accepted = refl

refused : bounds (each tuples replanned) (ledger-of (fst (resume 6 start))) ≡ from-to 14 15
refused = refl
