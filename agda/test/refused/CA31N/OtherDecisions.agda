{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31N: a summary is offered under the same name and fuel, and another decision.
-- expect: UnequalTerms
-- because: [] != ((c , true) ∷ [])
module CA31N.OtherDecisions where

open import Kics.Base
open import CA27M.Controls using (c)
open import CA30N.Controls using (keys-of-second)
open import CA31N.Controls
open import CA31N.Shelf
open Shelves same-name tree-of

accepted : Summary
accepted = summary (label first-name 9 []) keys-of-second

refused : Summary
refused = summary (label first-name 9 ((c , true) ∷ [])) keys-of-second
