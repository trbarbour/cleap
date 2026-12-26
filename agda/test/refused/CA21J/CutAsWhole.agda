{-# OPTIONS --safe --cubical-compatible #-}

-- At a cut a tuple may still be missing.
-- expect: UnequalTerms
-- because: 1 != 2 of type Nat
module CA21J.CutAsWhole where

open import Kics.Base
open import Kics.Runtime using (answers ; status ; exhausted ; cut)
open import CA15C.Finite using (size)
open import CA20E.Count using (delivered-now)
open import CA20E.Controls using (key)
open import CA21J.Tuples
open import CA21J.Controls

accepted : size (answers (run-of 1 just-x [] cut-left)) ≡ size (answers (run-of 2 just-x [] cut-left))
accepted = refl

refused : size (answers (run-of 1 just-which [] cut-left)) ≡ size (answers (run-of 2 just-which [] cut-left))
refused = refl
