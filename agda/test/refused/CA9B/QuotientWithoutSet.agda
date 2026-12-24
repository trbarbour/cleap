{-# OPTIONS --safe --cubical --guardedness #-}

-- Lookup leaves the quotient for the optional values, so these must be known to
-- form a set. Update stays inside, and needs no such hypothesis.
-- expect: UnequalTerms
-- because: of type Maybe V
module CA9B.QuotientWithoutSet where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Equality using (eqToPath)
open import Cubical.HITs.SetQuotients

open import CA9B.Keys
open import CA9B.Stores
open import CA9B.Quotient

module _ {K V : Type} (_≟_ : Decides K) where

  update-inside : K → V → Quotient {V = V} _≟_ → Quotient {V = V} _≟_
  update-inside = updateQ _≟_

  open import Kics.Base using (Maybe)

  look : isSet V → K → Quotient {V = V} _≟_ → Maybe V
  look setV k = rec (isSetMaybe setV) (λ s → find _≟_ s k) (λ s s' a → eqToPath (a k))

  look-anyway : K → Quotient {V = V} _≟_ → Maybe V
  look-anyway k = rec (λ _ _ _ _ → refl) (λ s → find _≟_ s k) (λ s s' a → eqToPath (a k))
