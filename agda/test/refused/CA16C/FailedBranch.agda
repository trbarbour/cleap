{-# OPTIONS --safe --cubical-compatible #-}

-- The key of the branch that fails is asked for too.
-- expect: UnequalTerms
-- because: just true != nothing of type Maybe Bool
module CA16C.FailedBranch where

open import Kics.Base
open import Kics.Runtime
open import CA13I.Replay
open import CA16C.Footprint
open import CA16C.First
open import CA16C.Controls

accepted : Matches (footprint (recorded 1 [] failing)) []
accepted = refl , refl , tt

refused : Matches (footprint (recorded 1 [] failing)) b-decided
refused = refl , refl , tt
