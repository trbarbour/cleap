{-# OPTIONS --safe --cubical-compatible #-}

-- A run that stopped at its budget has shown nothing, though this problem has no solution.
-- expect: UnequalTerms
-- because: != contradictory of type Progress 2
module CA13H.StoppedIsNoContradiction where

open import Kics.Base
open import CA13H.Store
open import CA13H.Query
open import CA13H.Controls

accepted : run 2 3 (start 2) broken ≡ contradictory
accepted = refl

refused : run 2 2 (start 2) broken ≡ contradictory
refused = refl
