{-# OPTIONS --safe --cubical-compatible #-}

-- The rotation isn't its own inverse, so a renaming in the wrong direction gives another term.
-- expect: UnequalTerms
-- because: rename (from turn) Spec.inside ≡ Turned.inside
module CA16E.OtherDirection where

open import Kics.Base
import CA13F.Spec as Spec
open import CA16E.Rename
open import CA16E.Expected
open import CA16E.Agree

control : rename (to turn) Spec.inside ≡ Turned.inside
control = refl

refused : rename (from turn) Spec.inside ≡ Turned.inside
refused = refl
