{-# OPTIONS --safe --cubical-compatible #-}

-- All tuples may be there at a cut. The status doesn't say so.
-- expect: UnequalTerms
-- because: cut != exhausted of type Kics.Runtime.Status
module CA21J.WholeAsFinal where

open import Kics.Base
open import Kics.Runtime using (answers ; status ; exhausted ; cut)
open import CA15C.Finite using (size)
open import CA20E.Count using (delivered-now)
open import CA20E.Controls using (key)
open import CA21J.Tuples
open import CA21J.Controls

accepted : answers (run-of 1 just-x [] cut-left) ≡ answers (run-of 2 just-x [] cut-left)
accepted = refl

refused : run-of 1 just-x [] cut-left ≡ run-of 2 just-x [] cut-left
refused = refl
