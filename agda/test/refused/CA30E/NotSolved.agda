{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30E: with one pair fewer than needed the limit is safe, but nothing says that it is
-- the lowest. The theorem `lowest-limit` asks for the test.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA30E.NotSolved where

open import Kics.Base
open import CA29D.Controls using (three ; x-true)
open import CA30E.Controls
open import CA30E.Grow using (heaviest)
open import CA30E.OfBlocks using (lowest-limit)
open import CA30E.Plan using (Plan)
open import CA30E.Best

accepted : (Q : Plan 0 3) → _
accepted = lowest-limit 2 (three x-true x-true x-true) refl

refused : (Q : Plan 0 3) → _
refused = lowest-limit 1 (three x-true x-true x-true) refl
