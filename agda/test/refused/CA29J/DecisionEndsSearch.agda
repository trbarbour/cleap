{-# OPTIONS --safe --cubical-compatible #-}

-- A verdict says nothing about the search. Without fuel it is cut, although no row wins.
-- expect: UnequalTerms
-- because: cut != exhausted of type
module CA29J.DecisionEndsSearch where

open import Kics.Base
open import Kics.Runtime using (exhausted)
open import CA20C.Controls using (xyz)
open import CA28F.Controls using (hopeless)
open import CA28F.Inspect using (leftmost)
open import CA29J.Ask
open import CA29J.Controls

accepted : search-says 1 [] hopeless ≡ exhausted
accepted = refl

refused : search-says 0 [] hopeless ≡ exhausted
refused = refl
