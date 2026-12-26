{-# OPTIONS --safe --cubical-compatible #-}

-- A full page is taken for the end of the search.
-- expect: UnequalTerms
-- because: filled != ended 0 exhausted of type Stop
module CA22E.FilledIsAll where

open import Kics.Base
open import Kics.Runtime
open import CA14C.Program
open import CA19B.Plan
open import CA20B.Plans
open import CA20B.Shared
open import CA22E.Plans
open import CA22E.Prefix
open import CA22E.Work
open import CA22E.Controls

accepted : stop (first-of 2 9 (always 7)) ≡ ended 0 exhausted
accepted = refl

refused : stop (first-of 1 9 (always 7)) ≡ ended 0 exhausted
refused = refl
