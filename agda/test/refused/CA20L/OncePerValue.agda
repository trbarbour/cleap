{-# OPTIONS --safe --cubical-compatible #-}

-- Equal answers of the second number are given once.
-- expect: UnequalTerms
-- because: != [] of type List Nat
module CA20L.OncePerValue where

open import Kics.Base
open import Kics.Runtime
open import CA10F.Workload using (independent ; full ; tree)
open import CA13I.Replay using (traced)
open import CA19L.Query using (first-number ; second-number ; same-first ; same-second)
open import CA20L.Priced
open import CA20L.Product
open import CA20L.Loose
open import CA20L.Controls

accepted : answers (serve 2 (record-of 9 [] (second-number 1))) ≡ 1 ∷ 0 ∷ 0 ∷ []
accepted = refl

refused : answers (serve 2 (record-of 9 [] (second-number 1))) ≡ 1 ∷ 0 ∷ []
refused = refl
