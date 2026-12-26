{-# OPTIONS --safe --cubical-compatible #-}

-- The bound of the second draw is the first number, so there is no certificate.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA21N.DependentBound where

open import Kics.Base
open import Kics.Runtime
open import Kics.Examples using (upToᴸ)
open import Meaning.Demand using (∅ ; _▸_ ; nat)
open import Search.Programs using (numᴸ)
open import CA10F.Workload using (looseᴱ ; looseᴸ ; triangleᴱ ; triangleᴸ)
open import CA10F.Linked using (looseᵗ ; triangleᵗ)
open import CA21N.Split
open import CA21N.Programs
open import CA21N.Certified
open import CA21N.Client
open import CA21N.Controls

accepted : (s : Supply) (n : Nat) → Independent (looseᴸ s (numᴸ n))
accepted = one-number looseᵗ refl

refused : (s : Supply) (n : Nat) → Independent (triangleᴸ s (numᴸ n))
refused = one-number triangleᵗ refl
