{-# OPTIONS --safe --cubical-compatible #-}

-- Two successes can show the same bits and still differ in every row. One of them can't stand for both.
-- expect: UnequalTerms
-- because: 1 != 2 of type Nat
module CA18C.MergedTags where

open import Kics.Base
open import CA15D.Rows using (map)
open import CA18C.Spec
open import CA18C.Regions
open import CA18C.Whole
open import CA18C.Controls

accepted : support 3 1 (merged 3 1 [] (start-account 1 x-or-not)) ≡ support 3 1 (start-account 1 x-or-not)
accepted = refl

refused : derivations (map (narrow 3 1 (seen-is true)) (merged 3 1 [] (start-account 1 x-or-not))) ≡ derivations (map (narrow 3 1 (seen-is true)) (start-account 1 x-or-not))
refused = refl
