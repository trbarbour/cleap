{-# OPTIONS --safe --cubical-compatible #-}

-- The number of completions isn't the number of tuples: private extensions show the same one.
-- expect: UnequalTerms
-- because: 10 != 2 of type Nat
module CA21J.Extensions where

open import Kics.Base
open import Kics.Runtime using (answers ; status ; exhausted ; cut)
open import CA15C.Finite using (size)
open import CA20E.Count using (delivered-now)
open import CA20E.Controls using (key)
open import CA21J.Tuples
open import CA21J.Controls

accepted : size (answers (run-of 1 just-x [] shared)) ≡ 2
accepted = refl

refused : delivered-now 2 1 key 1 [] shared ≡ size (answers (run-of 1 just-x [] shared))
refused = refl
