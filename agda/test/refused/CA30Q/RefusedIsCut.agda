{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30Q: a refused path is taken for "cut", where the search ends.
-- expect: UnequalTerms
-- because: exhausted != cut
module CA30Q.RefusedIsCut where

open import Kics.Base
open import Kics.Runtime using (outcome; cut; exhausted)
open import CA30Q.Controls using (ended)
open import CA30Q.Desk

accepted : reply indexed ended ≡ outcome [] exhausted
accepted = refl

refused : reply indexed ended ≡ outcome [] cut
refused = refl
