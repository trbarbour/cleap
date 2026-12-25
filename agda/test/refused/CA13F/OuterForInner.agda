{-# OPTIONS --safe --cubical-compatible #-}

-- A term in which the two draws are exchanged isn't the intended one, though both are well typed.
-- expect: UnequalTerms
-- because: exchangedᴱ ≡ Spec.change
module CA13F.OuterForInner where

open import Kics.Base
open import CA11H.Workload using (coin-links; change)
open import CA13F.Look
open import CA13F.Mistaken using (mistaken-links; exchanged)
import CA13F.Spec as Spec

accepted : termFor coin-links change ≡ Spec.change
accepted = refl

refused : termFor mistaken-links exchanged ≡ Spec.change
refused = refl
