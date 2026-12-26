{-# OPTIONS --safe --cubical-compatible #-}

-- The pair stands under a choice. No key is shared, but the check doesn't cover that.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA21N.UnderChoice where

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

accepted : split 0 wideᴱ (Still (∅ ▸ nat ▸ nat)) ≡ true
accepted = refl

refused : split 0 either-pairᴱ one-arg ≡ true
refused = refl
