{-# OPTIONS --safe --cubical-compatible #-}

-- Both paths show the same two tuples. Added, each one is counted twice.
-- expect: UnequalTerms
-- because: 4 != 2 of type Nat
module CA21J.Added where

open import Kics.Base
open import Kics.Runtime using (answers ; status ; exhausted ; cut)
open import CA15C.Finite using (size)
open import CA20E.Count using (delivered-now)
open import CA20E.Controls using (key)
open import CA21J.Tuples
open import CA21J.Controls

accepted : by-each-path both shared ≡ size (answers (run-of 1 both [] shared))
accepted = refl

refused : by-each-path just-x shared ≡ size (answers (run-of 1 just-x [] shared))
refused = refl
