{-# OPTIONS --safe --cubical-compatible #-}

-- The second number of the captured pair is searched once, and gives pairs that no search finds.
-- expect: UnequalTerms
-- because: 1 != 0 of type Nat
module CA21N.SearchedOnce where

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

accepted : client capturedᴱ one-arg c ≡ again-on c
accepted = refl

refused : once-on c ≡ again-on c
refused = refl
