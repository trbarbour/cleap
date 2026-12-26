{-# OPTIONS --safe --cubical-compatible #-}

-- The check compares the fields' own draws and forgets what their variables hold.
-- expect: UnequalTerms
-- because: true != false of type Bool
module CA21N.OwnDrawsOnly where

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

accepted : split 0 triangleᴱ one-arg ≡ false
accepted = refl

refused : own-draws-only triangleᴱ ≡ false
refused = refl
