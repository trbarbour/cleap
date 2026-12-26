{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21L: an index that forgets the last bit of a key takes two siblings for one. The
-- first of them is lost.
-- expect: UnequalTerms
-- because: true != false
module CA21L.SiblingsMerged where

open import Kics.Base
open import Kics.Runtime using (ID)
open import CA19F.Program using (distinct)
open import CA21L.Distinct
open import CA21L.Controls using (p; q; r; gather-by; parent)

accepted : keys-kept (gather-by (λ i → i) (p ∷ q ∷ r ∷ [])) ≡ distinct (p ∷ q ∷ r ∷ [])
accepted = refl

wrong : keys-kept (gather-by parent (p ∷ q ∷ r ∷ [])) ≡ distinct (p ∷ q ∷ r ∷ [])
wrong = refl
