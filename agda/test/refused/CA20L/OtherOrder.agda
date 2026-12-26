{-# OPTIONS --safe --cubical-compatible #-}

-- The answers are taken in the order of the second number.
-- expect: UnequalTerms
-- because: 1 != 0 of type Nat
module CA20L.OtherOrder where

open import Kics.Base
open import Kics.Runtime
open import CA10F.Workload using (independent ; full ; tree)
open import CA13I.Replay using (traced)
open import CA19L.Query using (first-number ; second-number ; same-first ; same-second)
open import CA20L.Priced
open import CA20L.Product
open import CA20L.Loose
open import CA20L.Controls

accepted : answers (loose-pairs 1 3 []) ≡ (1 , 1) ∷ (1 , 0) ∷ (1 , 0) ∷ (0 , 1) ∷ (0 , 0) ∷ (0 , 0) ∷ []
accepted = refl

refused : answers (loose-pairs 1 3 []) ≡ (1 , 1) ∷ (0 , 1) ∷ (1 , 0) ∷ (0 , 0) ∷ (1 , 0) ∷ (0 , 0) ∷ []
refused = refl
