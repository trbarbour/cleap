{-# OPTIONS --safe --cubical-compatible #-}

-- No proof of absence comes from a search that ran out of fuel.
-- expect: UnequalTerms
-- because: ⊤ !=<
module CutIsNotAbsence where

open import Kics.Base
open import Kics.Source
open import Kics.Lift
open import Kics.Examples

open import Kics.Runtime

absent : NoAnswer (observeNat (failedSumᴸ []))
absent = absence (run 0 (observeNat (failedSumᴸ [])))
