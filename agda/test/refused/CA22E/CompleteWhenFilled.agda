{-# OPTIONS --safe --cubical-compatible #-}

-- `complete` is asked of a full page.
-- expect: UnequalTerms
-- because: filled != (ended 0 exhausted) of type Stop
module CA22E.CompleteWhenFilled where

open import Kics.Base
open import Kics.Bag using (_≅_)
open import Kics.Runtime
open import CA14C.Program
open import CA19B.Plan
open import CA20B.Plans
open import CA20B.Shared
open import CA22E.Plans
open import CA22E.Prefix
open import CA22E.Work
open import CA22E.Controls

accepted : {v : Nat} → v ∈ (7 ∷ []) ≅ Derivation [] (tree (always 7)) v
accepted = complete rows-B listed-B (always 7) 2 9 [] 0 refl

refused : {v : Nat} → v ∈ (7 ∷ []) ≅ Derivation [] (tree (always 7)) v
refused = complete rows-B listed-B (always 7) 1 9 [] 0 refl
