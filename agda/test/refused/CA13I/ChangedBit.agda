{-# OPTIONS --safe --cubical-compatible #-}

-- The two states answer `b` differently, and `b` is a key of the tree.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA13I.ChangedBit where

open import Kics.Base
open import Kics.Runtime
open import CA13I.Keys
open import CA13I.Replay
open import CA13I.Cache
open import CA13I.Controls

accepted : Agree (keys small) one two
accepted = refl , refl , refl , tt

refused : Agree (keys small) one three
refused = refl , refl , refl , tt
