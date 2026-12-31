{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36D: a solved triple with a member outside the region isn't in the region's ledger.
-- expect: UnequalTerms
-- because: 1 != 2 of type Nat
module CA36D.OutsideDropped where

open import Kics.Base
open import CA15C.Finite using (size)
open import CA30R.Ledger using (look ; thirds)
open import CA36D.Controls
open import CA36D.Regions using (part ; as-family)

accepted : size (thirds (look two-triples (inr (inl tt)) (inl tt))) ≡ 2
accepted = refl

refused : size (thirds (look (part two-triples (as-family its-members)) (inr (inl tt)) (inl tt))) ≡ 2
refused = refl
