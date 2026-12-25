{-# OPTIONS --safe --cubical-compatible #-}

-- The bound variable is kept, but the older ones stay where they were outside the binder.
-- expect: UnequalTerms
-- because: renameBy unlifted (to turn) Spec.drawn ≡ Turned.drawn
module CA16E.OlderNotLifted where

open import Kics.Base
import CA13F.Spec as Spec
open import CA16E.Rename
open import CA16E.Expected
open import CA16E.Agree
open import CA16E.Mistaken

control : renameBy lift (to turn) Spec.drawn ≡ Turned.drawn
control = refl

refused : renameBy unlifted (to turn) Spec.drawn ≡ Turned.drawn
refused = refl
