{-# OPTIONS --safe --cubical-compatible #-}

-- Arguments whose choices may be those of the callee.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA12F.CalleeSupply where

open import Kics.Base
open import Kics.Runtime
open import Meaning.Demand using (here; there)
open import Link.Places using (TranslatesFor; var⁺)
open import CA12F.Spine
open import CA12F.Programs

control : TranslatesFor registered turned
control s = call-of s
  (ε⁺ ▹⁺ var⁺ (place 0 (right s)) (there here) ▹⁺ var⁺ (place 1 (right s)) here ▹⁺ var⁺ (place 2 (right s)) (there (there here))) threeᵗ

wrong : TranslatesFor registered turned
wrong s = call-of s
  (ε⁺ ▹⁺ var⁺ (place 0 (left s)) (there here) ▹⁺ var⁺ (place 1 (left s)) here ▹⁺ var⁺ (place 2 (left s)) (there (there here))) threeᵗ
