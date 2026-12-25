{-# OPTIONS --safe --cubical-compatible #-}

-- The third argument of `three` is ignored. A program that looks at its first constructor
-- isn't what the source term says.
-- expect: UnequalTerms
-- because: CA12F.Faults.forcing (x .snd)
module CA12F.EagerArgument where

open import Kics.Base
open import Link.Places using (Translates)
open import CA12F.Programs
open import CA12F.Faults using (eagerᴸ)

control : Translates threeᴱ threeᴸ
control s = threeᵗ s

wrong : Translates threeᴱ eagerᴸ
wrong s = threeᵗ s
