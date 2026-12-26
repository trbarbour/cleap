{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20F: the sum's keys, given as the keys of the whole tree. The answer reads `w`,
-- and `w`'s keys aren't among them. `covered-ends` asks for this proof before it lets
-- the list price a tree.
-- expect: UnequalTerms
-- because: !=< ⊥
module CA20F.UncoveredDraw where

open import Kics.Base
open import Kics.Types using (observePair)
open import CA18B.Justified using (Coveredᵀ)
open import CA19F.Program using (Point; keys-of)
open import CA20F.Support
open import CA20F.Controls using (carried-at)

private
  P : Point
  P = carried-at 0 1 0 0

accepted : Coveredᵀ (keys-of P) (observePair (Point.after P))
accepted = (inl tt , refl) , tt , tt

wrong : Coveredᵀ (support P) (observePair (Point.after P))
wrong = (inl tt , refl) , tt , tt
