{-# OPTIONS --safe --cubical-compatible #-}

-- One link for each later place and one equality for each pair are taken to be the same conditions,
-- and not only to have the same rows.
-- expect: UnequalTerms
-- because: of type List (CA14C.Program.Atom 3)
module CA20B.SameConditions where

open import Kics.Base
open import Kics.Runtime
open import CA14C.Project using (size)
open import CA15A.Solve using (by-store)
open import CA19A.Compile using (added)
open import CA19B.Plan
open import CA19B.Told using (told)
open import CA19B.Words using (stopped)
open import CA20B.Shared
open import CA20B.Plans
open import CA20B.Controls

accepted : rows-A 3 [] thrice [] ≡ by-store 3 by-pairs
accepted = refl

refused : added 3 [] thrice ≡ by-pairs
refused = refl
