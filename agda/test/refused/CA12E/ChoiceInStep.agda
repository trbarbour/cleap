{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA12E: a step that chooses itself. Accepted where only the arm for zero does:
-- CA12E.Derived.endingᵗ.
-- expect: GenericDocError
-- because: CA12E: there is a choice where nothing may choose
module CA12E.ChoiceInStep where

open import Kics.Base
open import Kics.Examples using (upTo)
open import Link.Places
open import CA12E.Produce
open import CA12E.Programs

chooses : TranslatesFor registered upTo
chooses = stepwise [] [] registered upTo
