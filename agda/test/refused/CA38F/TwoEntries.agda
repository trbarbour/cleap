{-# OPTIONS --safe --cubical-compatible #-}

-- Must be refused. Step CA38F: the same five members in two orders get two entries.
-- expect: UnequalTerms
-- because: 1 != 2 of type Nat
module CA38F.TwoEntries where

open import Kics.Base
open import CA15C.Finite using (size)
open import CA36E.Quads using (five)
open import CA37F.Anchor using (found)
open import CA38F.Controls using (q₁ ; q₂ ; q₃ ; q₄ ; q₅)
open import CA38F.Stream using (collect)

neighbour : size (collect (found (five q₁ q₂ q₃ q₄ q₅) 0 ∷ found (five q₃ q₅ q₁ q₄ q₂) 2 ∷ []) []) ≡ 1
neighbour = refl

refused : size (collect (found (five q₁ q₂ q₃ q₄ q₅) 0 ∷ found (five q₃ q₅ q₁ q₄ q₂) 2 ∷ []) []) ≡ 2
refused = refl
