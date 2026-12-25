{-# OPTIONS --safe --cubical-compatible #-}

-- The renaming is used under the binder as it is outside, so the bound variable moves too.
-- expect: UnequalTerms
-- because: renameBy unbound (to turn) Spec.renamed ≡ Turned.renamed
module CA16E.BoundRenamed where

open import Kics.Base
import CA13F.Spec as Spec
open import CA16E.Rename
open import CA16E.Expected
open import CA16E.Agree
open import CA16E.Mistaken

control : renameBy lift (to turn) Spec.renamed ≡ Turned.renamed
control = refl

refused : renameBy unbound (to turn) Spec.renamed ≡ Turned.renamed
refused = refl
