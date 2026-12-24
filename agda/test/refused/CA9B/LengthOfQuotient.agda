{-# OPTIONS --safe --cubical --guardedness #-}

-- A function on the quotient must be given with its congruence. For the size of the
-- normal form there is one; for the raw length `refl` is not one, and
-- CA9B.Quotient.no-length says that nothing is.
-- expect: UnequalTerms
-- because: length s ≡ length s'
module CA9B.LengthOfQuotient where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Equality using (eqToPath)
open import Cubical.Data.Nat using (isSetℕ)
open import Cubical.HITs.SetQuotients

open import Kics.Base using (Nat)
open import CA9B.Keys
open import CA9B.Normal
open import CA9B.Enumerations using (length)
open import CA9B.Controls using (size-respects)
open import CA9B.Quotient

size-of : Quotient {V = Nat} _≟_ → Nat
size-of = rec isSetℕ (λ s → length (normal _≟_ x-first s)) (λ s s' a → eqToPath (size-respects s s' a))

length-of : Quotient {V = Nat} _≟_ → Nat
length-of = rec isSetℕ length (λ s s' a → refl)
