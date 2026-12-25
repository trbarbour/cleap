{-# OPTIONS --safe --cubical-compatible #-}

-- A filter that drops the second entry moves the third to the second place, so its old number finds nothing.
-- expect: UnequalTerms
-- because: just 2 != nothing of type Maybe Nat
module CA14F.PlaceMoves where

open import Kics.Base
open import CA12D.Replay using (filter)
open import CA14F.Lists

ends-only : Nat → Bool
ends-only (suc zero) = false
ends-only _          = true

accepted : nth (filter ends-only (0 ∷ 1 ∷ 2 ∷ [])) (kept-before ends-only (0 ∷ 1 ∷ 2 ∷ []) 2) ≡ just 2
accepted = after-filter ends-only (0 ∷ 1 ∷ 2 ∷ []) 2 refl tt

refused : nth (filter ends-only (0 ∷ 1 ∷ 2 ∷ [])) 2 ≡ just 2
refused = after-filter ends-only (0 ∷ 1 ∷ 2 ∷ []) 2 refl tt
