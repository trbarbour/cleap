{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13F, the second boundary: the source terms that the registry has for CA11H's
-- queries, beside the handwritten ones. `Exp` has constructors only, so these equations are
-- equality of syntax: the same variables at the same places. Everything that the queries
-- call is compared too, so nothing below them is taken from a reader.
module CA13F.Reified where

open import Kics.Base
open import Kics.Examples using (upTo)
open import CA11H.Workload using (coin-links; change; redrawn; less; minus; settled)
open import CA13F.Look
import CA13F.Spec as Spec

upTo-term : termFor coin-links upTo ≡ Spec.upTo
upTo-term = refl
plus-term : termFor coin-links _+_ ≡ Spec.plus
plus-term = refl
less-term : termFor coin-links less ≡ Spec.less
less-term = refl
minus-term : termFor coin-links minus ≡ Spec.minus
minus-term = refl
settled-term : termFor coin-links settled ≡ Spec.settled
settled-term = refl

change-term : termFor coin-links change ≡ Spec.change
change-term = refl
redrawn-term : termFor coin-links redrawn ≡ Spec.redrawn
redrawn-term = refl
