{-# OPTIONS --safe --cubical-compatible #-}

-- The second number reads the keys of the first one, and the product is used without the test.
-- expect: UnequalTerms
-- because: 1 != 0 of type Nat
module CA20L.DependentTriangle where

open import Kics.Base
open import Kics.Runtime
open import CA10F.Workload using (independent ; full ; tree)
open import CA13I.Replay using (traced)
open import CA19L.Query using (first-number ; second-number ; same-first ; same-second)
open import CA20L.Priced
open import CA20L.Product
open import CA20L.Loose
open import CA20L.Controls

accepted : checked 9 [] (same-first 1) (same-second 1) ≡ search 9 [] (tree full 1)
accepted = refl

refused : pairs 9 [] (same-first 1) (same-second 1) ≡ search 9 [] (tree full 1)
refused = refl
