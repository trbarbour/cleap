{-# OPTIONS --safe --cubical-compatible #-}

-- The caller has decided a key of the second tree, and the record was made without that.
-- expect: UnequalTerms
-- because: 1 != 0 of type Nat
module CA20L.OtherDecision where

open import Kics.Base
open import Kics.Runtime
open import CA10F.Workload using (independent ; full ; tree)
open import CA13I.Replay using (traced)
open import CA19L.Query using (first-number ; second-number ; same-first ; same-second)
open import CA20L.Priced
open import CA20L.Product
open import CA20L.Loose
open import CA20L.Controls

accepted : serve 9 (record-of 9 ((bound , true) ∷ []) (second-number 1)) ≡ search 9 ((bound , true) ∷ []) (second-number 1)
accepted = refl

refused : serve 9 (record-of 9 [] (second-number 1)) ≡ search 9 ((bound , true) ∷ []) (second-number 1)
refused = refl
