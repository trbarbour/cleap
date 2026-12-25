{-# OPTIONS --safe --cubical-compatible #-}

-- Without a transition the work isn't less, so a loop with this quota has no proof that it ends.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA14B.ZeroQuota where

open import Kics.Base
open import Kics.Runtime
open import CA11F.Machine
open import CA11F.Work using (work)
open import CA14B.Controls using (twins)

accepted : suc (work (resume 1 (start 1 [] twins))) ≤ work (start 1 [] twins)
accepted = tt

refused : suc (work (resume 0 (start 1 [] twins))) ≤ work (start 1 [] twins)
refused = tt
