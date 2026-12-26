{-# OPTIONS --safe --cubical-compatible #-}

-- With 3 units a way without an answer is cut in the continuation.
-- expect: UnequalTerms
-- because: cut != exhausted of type Status
module CA22J.FailedWay where

open import Kics.Base
open import Kics.Runtime
open import CA13I.Keys using (Agree)
open import CA20L.Product using (Separate ; pair)
open import CA22J.Continue
open import CA22J.Threaded
open import CA22J.Sums
open import CA22J.Controls

accepted : by-product only-five 4 ≡ outcome (5 ∷ 5 ∷ []) exhausted
accepted = refl

refused : by-product only-five 3 ≡ outcome (5 ∷ 5 ∷ []) exhausted
refused = refl
