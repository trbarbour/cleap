{-# OPTIONS --safe --cubical-compatible #-}

-- The two translations of keys are taken to give the same conditions, and not only the same rows.
-- expect: UnequalTerms
-- because: of type List (CA14C.Program.Atom 3)
module CA20B.SameConditions where

open import Kics.Base
open import Kics.Runtime
open import CA14C.Project using (size)
open import CA19A.Compile using (added)
open import CA19B.Plan
open import CA19B.Told using (told)
open import CA19B.Words using (stopped)
open import CA20B.Shared
open import CA20B.Plans
open import CA20B.Controls

accepted : rows-A 3 [] thrice [] ≡ rows-B 3 [] thrice []
accepted = refl

refused : added 3 [] thrice ≡ told 3 [] thrice
refused = refl
