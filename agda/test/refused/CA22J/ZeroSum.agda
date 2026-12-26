{-# OPTIONS --safe --cubical-compatible #-}

-- Two zeros have no number below their sum.
-- expect: UnequalTerms
-- because: [] != (0 , 0) ∷ [] of type List (Nat × Nat)
module CA22J.ZeroSum where

open import Kics.Base
open import Kics.Runtime
open import CA13I.Keys using (Agree)
open import CA20L.Product using (Separate ; pair)
open import CA22J.Continue
open import CA22J.Threaded
open import CA22J.Sums
open import CA22J.Controls

accepted : search 3 [] (sums-tree 1) ≡ outcome ((2 , 1) ∷ (2 , 0) ∷ (1 , 0) ∷ (1 , 0) ∷ []) exhausted
accepted = refl

refused : search 3 [] (sums-tree 1) ≡ outcome ((2 , 1) ∷ (2 , 0) ∷ (1 , 0) ∷ (1 , 0) ∷ (0 , 0) ∷ []) exhausted
refused = refl
