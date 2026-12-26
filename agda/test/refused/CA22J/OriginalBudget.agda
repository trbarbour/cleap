{-# OPTIONS --safe --cubical-compatible #-}

-- Every continuation starts with the limit of the whole search.
-- expect: UnequalTerms
-- because: 6 != 5 of type Nat
module CA22J.OriginalBudget where

open import Kics.Base
open import Kics.Runtime
open import CA13I.Keys using (Agree)
open import CA20L.Product using (Separate ; pair)
open import CA22J.Continue
open import CA22J.Threaded
open import CA22J.Sums
open import CA22J.Controls

accepted : threading what-is-left all-of (searching one-more) 3 [] one-of-two one-of-three ≡ whole one-more 3
accepted = refl

refused : threading whole-limit all-of (searching one-more) 3 [] one-of-two one-of-three ≡ whole one-more 3
refused = refl
