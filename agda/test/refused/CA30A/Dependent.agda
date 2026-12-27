{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30A: evidence for a query whose second draw goes up to its first one. That draw is
-- no `upTo` of a numeral. `CA30A.Controls.ordinary-answer` has its ordinary answer.
-- expect: UnequalTerms
-- because: choiceᴺ
module CA30A.Dependent where

open import Kics.Base
open import CA19F.Certified
open import CA19F.Queries using (bundle-offer)
open import CA30A.Caller
open import CA30A.Controls using (dependent)

accepted : Chain-offer stamps-offer [] (arguments 2 2 0 0)
accepted = an-upTo _ 2 refl , an-upTo _ 0 refl , an-upTo _ 0 refl , tt

refused : Chain-offer bundle-offer [] dependent
refused = an-upTo _ 2 refl , an-upTo _ 2 refl , an-upTo _ 0 refl , tt
