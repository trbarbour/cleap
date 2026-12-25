{-# OPTIONS --safe --cubical-compatible #-}

-- A value that is returned from two rows counts twice.
-- expect: UnequalTerms
-- because: 1 != 2 of type Nat
module CA14C.DroppedCopies where

open import Kics.Base
open import Kics.Runtime
open import CA14C.Program
open import CA14C.Paths
open import CA14C.Order
open import CA14C.Project
open import CA14C.Contract
open import CA14C.Controls

accepted : copies 1 (true , tt) (answers (search 2 [] (program 2 two [] (see 2 first-bit)))) ≡ completions 2 first-bit [] (true , tt)
accepted = refl

refused : copies 1 (true , tt) (answers (search 2 [] undrawn)) ≡ completions 2 first-bit [] (true , tt)
refused = refl
