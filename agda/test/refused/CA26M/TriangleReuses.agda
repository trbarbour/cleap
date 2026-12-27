{-# OPTIONS --safe --cubical-compatible #-}

-- The first field has no draw of its own, and is said to have some after the shared ones.
-- expect: UnequalTerms
-- because: shared-only != shared-first of type Forecast
module CA26M.TriangleReuses where

open import Kics.Base
open import CA10F.Workload using (triangleᴱ)
open import CA21N.Programs using (capturedᴱ)
open import CA26M.Certified
open import CA26M.Forecast

accepted : on-numbers capturedᴱ ≡ shared-first
accepted = refl

refused : on-numbers triangleᴱ ≡ shared-first
refused = refl
