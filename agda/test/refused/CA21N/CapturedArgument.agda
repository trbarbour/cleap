{-# OPTIONS --safe --cubical-compatible #-}

-- Both fields read one argument, and the caller has drawn it.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA21N.CapturedArgument where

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

accepted : split 0 besideᴱ one-arg ≡ true
accepted = refl

refused : split 1 besideᴱ open-argument ≡ true
refused = refl
