{-# OPTIONS --safe --cubical-compatible #-}

-- Every caller selects with the limit of the whole search, and not with what it has left.
-- expect: UnequalTerms
-- because: 1 != 0 of type Nat
module CA20L.WholeLimit where

open import Kics.Base
open import Kics.Runtime
open import CA10F.Workload using (independent ; full ; tree)
open import CA13I.Replay using (traced)
open import CA19L.Query using (first-number ; second-number ; same-first ; same-second)
open import CA20L.Priced
open import CA20L.Product
open import CA20L.Loose
open import CA20L.Controls

accepted : loose-pairs 1 2 [] ≡ search 2 [] (tree independent 1)
accepted = refl

refused : whole-limit 2 [] (first-number 1) (second-number 1) ≡ search 2 [] (tree independent 1)
refused = refl
