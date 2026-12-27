{-# OPTIONS --safe --cubical-compatible #-}

-- The shared draws come last, and are said to come first.
-- expect: UnequalTerms
-- because: unknown != shared-first of type Forecast
module CA26M.LateIsForeseen where

open import Kics.Base
open import CA26M.Certified
open import CA26M.Forecast
open import CA26M.Programs

accepted : on-numbers earlyᴱ ≡ shared-first
accepted = refl

refused : on-numbers lateᴱ ≡ shared-first
refused = refl
