{-# OPTIONS --safe --cubical-compatible #-}

-- The stores of the pending items can't be dropped at a pause.
-- expect: UnequalTerms
-- because: 3 != 2
module CA13B.ForgottenStore where

open import Kics.Base
open import Kics.Runtime
open import CA10E.Controls using (again)
open import CA13B.Machine
open import CA13B.Simulation
open import CA13B.Controls

accepted : search 2 [] again ≡ reports (finish (resume 3 (root 2 again)))
accepted = refl

refused : search 2 [] again ≡ reports (finish (forget (resume 3 (root 2 again))))
refused = refl
