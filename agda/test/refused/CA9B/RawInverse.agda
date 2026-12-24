{-# OPTIONS --safe --cubical-compatible #-}

-- Normalising isn't the identity on lists: it drops a hidden binding. The same
-- statement for lookups is accepted, and so is the identity on a normal form.
-- expect: UnequalTerms
-- because: [] != (x , 7) ∷ []
module CA9B.RawInverse where

open import Kics.Base
open import CA9B.Keys
open import CA9B.Normal
open import CA9B.Controls

observed : normal _≟_ x-first hidden ≈ hidden
observed = observed-inverse hidden

on-normal-form : normal _≟_ x-first bare ≡ bare
on-normal-form = refl

raw : normal _≟_ x-first hidden ≡ hidden
raw = refl
