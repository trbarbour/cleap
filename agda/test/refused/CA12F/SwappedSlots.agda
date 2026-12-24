{-# OPTIONS --safe --cubical-compatible #-}

-- `turned a b c` is `three b c a`. A spine that gives the first two arguments in the other
-- order is one for another program.
-- expect: UnequalTerms
-- because: here != there here of type
module CA12F.SwappedSlots where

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
  (ε⁺ ▹⁺ var⁺ (place 0 (right s)) here ▹⁺ var⁺ (place 1 (right s)) (there here) ▹⁺ var⁺ (place 2 (right s)) (there (there here))) threeᵗ
