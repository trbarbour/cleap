{-# OPTIONS --safe --cubical-compatible #-}

-- A continuation must be answered by the new state.
-- expect: UnequalTerms
-- because: 0 != 10 of type Nat
module CA16C.StaleState where

open import Kics.Base
open import Kics.Runtime
open import CA13I.Replay
open import CA16C.Footprint
open import CA16C.First
open import CA16C.Controls

accepted : replay b-right reads-b (traces (recorded 1 b-left coin)) ≡ search 1 b-right (coin >>=ᵀ reads-b)
accepted = refl

refused : replay b-left reads-b (traces (recorded 1 b-left coin)) ≡ search 1 b-right (coin >>=ᵀ reads-b)
refused = refl
