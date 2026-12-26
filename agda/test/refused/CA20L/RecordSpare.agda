{-# OPTIONS --safe --cubical-compatible #-}

-- The spare fuel is that of the walk that made the record. The pairs are right, and what a later draw may use isn't.
-- expect: UnequalTerms
-- because: 3 != 2 of type Nat
module CA20L.RecordSpare where

open import Kics.Base
open import Kics.Runtime
open import CA10F.Workload using (independent ; full ; tree)
open import CA13I.Replay using (traced)
open import CA19L.Query using (first-number ; second-number ; same-first ; same-second)
open import CA20L.Priced
open import CA20L.Product
open import CA20L.Loose
open import CA20L.Controls

accepted : pair-traces 5 [] (first-number 1) (second-number 1) ≡ traced 5 [] (tree independent 1)
accepted = refl

refused : record-spare 5 [] (first-number 1) (second-number 1) ≡ traced 5 [] (tree independent 1)
refused = refl
