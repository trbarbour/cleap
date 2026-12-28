{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32F: one row lies in x. Its triple with two further blocks is 0, and that of x is 1. If a
-- sweep passed the 0 on to x, CA31D's condition would fail: a solved triple below its number.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA32F.CopiedTriple where

open import Kics.Base
open import Kics.Runtime using (_≤_)
open import CA27F.Union using (joint ; tuples)
open import CA29D.Controls using (x-true)
open import CA30F.Controls using (one-row)
open import CA31F.Controls using (x-not-h)

accepted : tuples (joint (joint one-row x-not-h) x-not-h) ≤ tuples (joint (joint one-row x-not-h) x-not-h)
accepted = tt

refused : tuples (joint (joint x-true x-not-h) x-not-h) ≤ tuples (joint (joint one-row x-not-h) x-not-h)
refused = tt
