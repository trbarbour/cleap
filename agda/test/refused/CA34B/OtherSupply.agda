{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34B: derived names for the supply [], used at `left []`. The row (2 , 1) comes back.
-- expect: UnequalTerms
-- because: 2 != 0
module CA34B.OtherSupply where

open import Kics.Base
open import Kics.Runtime
open import CA31A.Stock using (no)
open import CA33Q.Names using (said; long)
open import CA34B.Derived

accepted : search 6 (names change (left []) 4 4 2 (said long 1 no ∷ [])) (tree change (left []) 4 4 2) ≡ outcome ((4 , 0) ∷ (0 , 2) ∷ []) exhausted
accepted = refl

refused : search 6 (names change [] 4 4 2 (said long 1 no ∷ [])) (tree change (left []) 4 4 2) ≡ outcome ((4 , 0) ∷ (0 , 2) ∷ []) exhausted
refused = refl
