{-# OPTIONS --safe --cubical-compatible #-}

-- What the first answer asked for is less than what the whole run asked for.
-- expect: UnequalTerms
-- because: just false != nothing of type Maybe Bool
module CA16C.FirstAnswer where

open import Kics.Base
open import Kics.Runtime
open import CA13I.Replay
open import CA16C.Footprint
open import CA16C.First
open import CA16C.Controls

accepted : Matches (snd (peek 2 [] [] skip)) b-left
accepted = refl , tt

refused : Matches (footprint (recorded 2 [] skip)) b-left
refused = refl , refl , tt
