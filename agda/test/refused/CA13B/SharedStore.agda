{-# OPTIONS --safe --cubical-compatible #-}

-- One store for the whole frontier: what the left side decided is found on the right.
-- expect: UnequalTerms
-- because: 2 != 3
module CA13B.SharedStore where

open import Kics.Base
open import Kics.Runtime
open import CA13B.Machine
open import CA13B.Simulation
open import CA13B.Controls

accepted : search 2 [] parting ≡ reports (finish (resume 2 (root 2 parting)))
accepted = refl

refused : search 2 [] parting ≡ shared 2 parting
refused = refl
