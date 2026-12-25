{-# OPTIONS --safe --cubical-compatible #-}

-- The generator's term for the parameters c, t, b isn't the one for t, b, c.
-- expect: UnequalTerms
-- because: renamedᴱ ≡ Spec.renamed
module CA16E.OrderForgotten where

open import Kics.Base
open import CA13F.Look
import CA13F.Spec as Spec
open import CA16E.Expected using (module Turned)
open import CA16E.Rotated

control : termFor rotated-links renamed ≡ Turned.renamed
control = refl

refused : termFor rotated-links renamed ≡ Spec.renamed
refused = refl
