{-# OPTIONS --safe --cubical-compatible #-}

-- A number with a zero in front. Without the zero the line is read (`CA38J.Controls.a-transcript`).
-- expect: UnequalTerms
-- because: nothing != just
module CA38J.LeadingZero where

open import Kics.Base
open import CA37I.Adapter using (old)
open import CA38J.Controls using (chars; first-page)
open import CA38J.Lines

is-read : read-line old (chars "0,1 | 020 cut") ≡ just first-page
is-read = refl
