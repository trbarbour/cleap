{-# OPTIONS --safe --cubical-compatible #-}

-- The failed branch isn't counted, though it needs more fuel than there is.
-- expect: UnequalTerms
-- because: cut != exhausted of type Status
module CA22K.FailureForgotten where

open import Kics.Base
open import Kics.Runtime
open import CA13I.Keys using (keys)
open import CA20L.Controls using (size)
open import CA20L.Product using (pairs)
open import CA22K.Condition
open import CA22K.Controls
open import CA22K.Overhead
open import CA22K.Tests

accepted : guarded-pairs 1 [] (choice p (ret 1) (choice q fail fail)) (ret 4) ≡ outcome ((1 , 4) ∷ []) cut
accepted = refl

refused : guarded-pairs 1 [] (choice p (ret 1) (choice q fail fail)) (ret 4) ≡ outcome ((1 , 4) ∷ []) exhausted
refused = refl
