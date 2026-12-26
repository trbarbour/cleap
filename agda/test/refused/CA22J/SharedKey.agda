{-# OPTIONS --safe --cubical-compatible #-}

-- The second tree has a key of the first one.
-- expect: UnequalTerms
-- because: 4 != 2 of type Nat
module CA22J.SharedKey where

open import Kics.Base
open import Kics.Runtime
open import CA13I.Keys using (Agree)
open import CA20L.Product using (Separate ; pair)
open import CA22J.Continue
open import CA22J.Threaded
open import CA22J.Sums
open import CA22J.Controls

accepted : size (answers (by-product (λ v → ret 0) 3)) ≡ 4
accepted = refl

refused : size (answers (continued (searching λ v → ret 0) 3 [] one-of-two shares)) ≡ size (answers (search 3 [] (pair one-of-two shares >>=ᵀ λ v → ret 0)))
refused = refl
