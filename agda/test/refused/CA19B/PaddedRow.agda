{-# OPTIONS --safe --cubical-compatible #-}

-- The short branch gets a free second bit, and so its answer comes twice.
-- expect: UnequalTerms
-- because: 4 != 3 of type Nat
module CA19B.PaddedRow where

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

accepted : size (answers (search 2 [] (program 2 (a , a , tt) [] λ _ → 7))) ≡ size (answers (search 2 [] (tree (sevens a a))))
accepted = refl

refused : size (answers (search 2 [] (program 2 (a , b , tt) [] λ _ → 7))) ≡ size (answers (search 2 [] (tree (sevens a b))))
refused = refl
