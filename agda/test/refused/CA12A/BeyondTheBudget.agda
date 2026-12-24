{-# OPTIONS --safe --cubical-compatible #-}

-- The value 7 is returned at budget 1. Its second occurrence costs 2.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA12A.BeyondTheBudget where

open import Kics.Base
open import Kics.Runtime
open import CA12A.Layers
open import CA11E.Controls using (sevens; near; far)
open import CA12A.Ranked

accepted : Σ (7 ∈ answers (ranked 1 [] sevens)) λ x → readˡ 1 [] sevens x ≡ near
accepted = boughtˡ 1 [] sevens near tt

refused : Σ (7 ∈ answers (ranked 1 [] sevens)) λ x → readˡ 1 [] sevens x ≡ far
refused = boughtˡ 1 [] sevens far tt
