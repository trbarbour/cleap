{-# OPTIONS --safe --cubical-compatible #-}

-- A cut on the left saves the status its right side. A cut on the right saves nothing.
-- The accepted twin is `twin`, where the cheap side comes first.
-- expect: UnequalTerms
-- because: 11 != 4 of type Nat
module CA11B.CutRightSaves where

open import Kics.Base
open import Kics.Runtime
open import CA11B.Trees
open import CA11B.Work

twin : for-status 3 [] (grow cut-left 2) ≡ suc (for-status 2 (([] , false) ∷ []) (overrun 3 (left [])))
twin = refl

right-saves : for-status 3 [] (grow cut-right 2) ≡ suc (for-status 2 (([] , true) ∷ []) (overrun 3 (right [])))
right-saves = refl
