{-# OPTIONS --safe --cubical-compatible #-}

-- The second key needs a unit too, and the theorem asks for it.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA18D.OneUnitShort where

open import Kics.Base
open import Kics.Runtime
open import CA14C.Program
open import CA18D.Word
open import CA18D.Paths
open import CA18D.Order
open import CA18D.Keyed
open import CA18D.Controls

accepted : search 2 [] (program 3 back [] row) ≡ outcome (map row (consistent-models 3 [] back [])) exhausted
accepted = ordered 3 [] back [] row 2 tt

refused : search 1 [] (program 3 back [] row) ≡ outcome (map row (consistent-models 3 [] back [])) exhausted
refused = ordered 3 [] back [] row 1 tt
