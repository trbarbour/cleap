{-# OPTIONS --safe --cubical-compatible #-}

-- The first tree has paid for the shared key, and the record asks for its price again.
-- expect: UnequalTerms
-- because: [] != (1 , 8) ∷ [] of type List (Nat × Nat)
module CA22K.PaidTwice where

open import Kics.Base
open import Kics.Runtime
open import CA13I.Keys using (keys)
open import CA20L.Controls using (size)
open import CA20L.Product using (pairs)
open import CA22K.Condition
open import CA22K.Controls
open import CA22K.Overhead
open import CA22K.Tests

accepted : guarded-pairs 1 [] careful-first careful-second ≡ outcome ((1 , 8) ∷ []) exhausted
accepted = refl

refused : pairs 1 [] careful-first careful-second ≡ outcome ((1 , 8) ∷ []) exhausted
refused = refl
