{-# OPTIONS --safe --cubical-compatible #-}

-- Two terms that overlap, taken for the union of what they stand for. The tuple 11 is in both.
-- expect: UnequalTerms
-- because: 4 != 3
module CA33G.UnionOfTerms where

open import Kics.Base
open import CA27F.Controls using (two-of)
open import CA31G.OfBlocks using (mass)
open import CA33G.Controls
open import CA33G.Sum

accepted : sum-mass (of-weight 1 either) (two-of []) ≡ mass either (two-of [])
accepted = refl

refused : sum-mass one-or-other (two-of []) ≡ mass either (two-of [])
refused = refl
