{-# OPTIONS --safe --cubical-compatible #-}

-- A limit of the source language: `failure` is a number. A guard on pairs has to fail in a field.
-- expect: UnequalTerms
-- because: Nat !=< Pair
module CA11H.FailedPair where

open import Kics.Base
open import Kics.Source
open import Kics.Types

accepted refused : Nat → Pair → Pair
accepted zero    p = p
accepted (suc _) p = pair failure failure
refused zero    p = p
refused (suc _) p = failure
