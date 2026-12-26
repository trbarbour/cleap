{-# OPTIONS --safe --cubical-compatible #-}

-- No word succeeds, so the search is said to be exhausted, though a branch stopped.
-- expect: UnequalTerms
-- because: cut != exhausted of type Status
module CA19B.HiddenCut where

open import Kics.Base
open import Kics.Bag using (cong)
open import Kics.Runtime
open import CA14C.Program
open import CA14C.Project using (size)
open import CA15A.Solve using (by-store)
open import CA18D.Word using (need)
open import CA19B.Told
open import CA19B.Plan
open import CA19B.Words
open import CA19B.Table
open import CA19B.Controls

accepted : search 2 [] (tree all-fail) ≡ outcome [] exhausted
accepted = refl

refused : search 1 [] (tree all-fail) ≡ outcome [] exhausted
refused = refl
