{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA12E: the ordinary certificate of `other` passed off as a quiet one. The producer
-- takes it, and the checker doesn't. Accepted with one that is quiet:
-- CA12E.Derived.throughAgain°.
-- expect: UnequalTerms
-- because: != Link.Translate.Region.nowhere of type Link.Translate.Region
module CA12E.OrdinaryCertificate where

open import Kics.Base
open import Kics.Examples using (otherᴱ)
open import Coverage using (otherᵗ)
open import Link.Places
open import CA12E.Produce
open import CA12E.Programs

passed-off : TranslatesFor registered throughOther
passed-off = stepwise ((quote otherᴱ , quote otherᵗ) ∷ []) [] registered throughOther
