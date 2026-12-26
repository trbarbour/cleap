{-# OPTIONS --safe --cubical-compatible #-}

-- A caller has more fuel than the limit of the record.
-- expect: UnequalTerms
-- because: 0 != 1 of type Nat
module CA20L.PastLimit where

open import Kics.Base
open import Kics.Runtime
open import CA10F.Workload using (independent ; full ; tree)
open import CA13I.Replay using (traced)
open import CA19L.Query using (first-number ; second-number ; same-first ; same-second)
open import CA20L.Priced
open import CA20L.Product
open import CA20L.Loose
open import CA20L.Controls

accepted : serve 1 (record-of 1 [] (second-number 1)) ≡ search 1 [] (second-number 1)
accepted = refl

refused : serve 2 (record-of 1 [] (second-number 1)) ≡ search 2 [] (second-number 1)
refused = refl
