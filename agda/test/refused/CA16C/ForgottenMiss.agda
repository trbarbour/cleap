{-# OPTIONS --safe --cubical-compatible #-}

-- The root was open in the old run, and is decided in the new state.
-- expect: UnequalTerms
-- because: just false != nothing of type Maybe Bool
module CA16C.ForgottenMiss where

open import Kics.Base
open import Kics.Runtime
open import CA13I.Replay
open import CA16C.Footprint
open import CA16C.First
open import CA16C.Controls

accepted : Matches (footprint (recorded 0 [] coin)) b-left
accepted = refl , tt

refused : Matches (footprint (recorded 0 [] coin)) left-decided
refused = refl , tt
