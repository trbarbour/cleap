{-# OPTIONS --safe --cubical-compatible #-}

-- The same values from the other binder.
-- expect: UnequalTerms
-- because: there here != here of type
module CA12H.OtherBinder where

open import Kics.Base
open import Meaning.Demand using (var; here; there)
open import CA12H.Entries using (sourceOf)
open import CA12H.Programs

control : sourceOf own-links outer ≡ two-draws (var (there here))
control = refl

wrong : sourceOf own-links outer ≡ two-draws (var here)
wrong = refl
