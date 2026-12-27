{-# OPTIONS --safe --cubical-compatible #-}

-- Without the types: equal bounds are no evidence. The verdict of another plan is wrong.
-- expect: UnequalTerms
-- because: true != false of type Bool
module CA30J.EqualBounds where

open import Kics.Base
open import CA29J.Ask using (Verdict ; missed)
open import CA29J.Controls using (module Shown ; show)
open import CA30J.Controls
open import CA30J.Tied

is-no : Verdict → Bool
is-no missed = true
is-no _      = false

accepted : is-no (Shown.said (crossed eight-of-deep 0 eight-of-deep 3)) ≡ is-no (Shown.said (show (demand eight-of-deep 3)))
accepted = refl

refused : is-no (Shown.said (crossed eight-of-deep 0 eight-of-all 3)) ≡ is-no (Shown.said (show (demand eight-of-all 3)))
refused = refl
