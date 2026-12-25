{-# OPTIONS --safe --cubical-compatible #-}

-- The footprints are equal, and the fuel isn't.
-- expect: UnequalTerms
-- because: cut != exhausted of type Status
module CA16C.OtherFuel where

open import Kics.Base
open import Kics.Runtime
open import CA13I.Replay
open import CA16C.Footprint
open import CA16C.First
open import CA16C.Controls

accepted : status (traced 0 [] coin) ≡ status (traces (recorded 0 [] coin))
accepted = refl

refused : status (traced 0 [] coin) ≡ status (traces (recorded 1 [] coin))
refused = refl
