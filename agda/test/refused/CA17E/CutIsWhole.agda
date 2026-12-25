{-# OPTIONS --safe --cubical-compatible #-}

-- A reading that saw the end at a cut has what the fuel pays for. It isn't all that the source has.
-- expect: UnequalTerms
-- because: cut != exhausted
module CA17E.CutIsWhole where

open import Kics.Base
open import Kics.Bag using (_≅_)
open import Kics.Runtime
open import CA11J.Streams using (front)
open import CA17E.Certified
open import CA17E.Controls

paid-for : {v : Nat × Nat} (d : Whole.Yields v) → Whole.cost d ≤ 4 → Whole.Read d
paid-for = Whole.all-paid cut refl

whole : {v : Nat × Nat} → v ∈ front Whole.part ≅ Whole.Yields v
whole = Whole.all-derived refl
