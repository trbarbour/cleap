{-# OPTIONS --safe --cubical-compatible #-}

-- Equal results of different paths are returned once.
-- expect: UnequalTerms
-- because: [] !=
module CA19B.MergedAnswers where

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

accepted : 7 ∷ [] ≡ answers (search 1 [] (tree (sevens a b)))
accepted = refl

refused : 7 ∷ [] ≡ answers (search 2 [] (tree (sevens a b)))
refused = refl
