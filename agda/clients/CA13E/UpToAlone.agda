{-# OPTIONS --safe --cubical-compatible #-}

-- `upTo` without any other certificate, for agda/ca13e/fault.sh.
module CA13E.UpToAlone where

open import Kics.Examples using (upTo; links; upToᴸ)
open import Meaning.Demand using (here; there)
open import Link.Places using (TranslatesFor; zero⁺; suc⁺; var⁺)
open import Kics.Runtime using (left)
open import CA13E.Step
open import CA13E.Equations

upToᵗ : TranslatesFor links upTo
upToᵗ = recursion upToᴸ here zero⁺ (chosen-right (λ s → suc⁺ s (var⁺ (left s) (there here))) recursive) (unfolds upToᴸ)
