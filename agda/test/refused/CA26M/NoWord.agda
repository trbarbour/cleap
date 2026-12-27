{-# OPTIONS --safe --cubical-compatible #-}

-- The caller doesn't say that the number holds nothing but choices.
-- expect: UnequalTerms
-- because: unknown != shared-first of type Forecast
module CA26M.NoWord where

open import Kics.Base
open import CA21N.Programs using (besideᴱ)
open import CA26M.Controls
open import CA26M.Forecast

accepted : forecast besideᴱ (tt , flat-number) ≡ shared-first
accepted = refl

refused : forecast besideᴱ (tt , no-word) ≡ shared-first
refused = refl
