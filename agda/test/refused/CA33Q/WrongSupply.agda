{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33Q: names made for the guide's supply, used at another one. The pair (4 , 0) comes back.
-- expect: UnequalTerms
-- because: 4 != 0
module CA33Q.WrongSupply where

open import Kics.Base
open import Kics.Runtime
open import CA31A.Stock using (yes; no)
open import CA33Q.Names
open import CA33Q.Mapped

accepted : search 6 (names-at (right []) 4 2 (said short 4 no ∷ [])) (tree-at (right []) 4 4 2) ≡ outcome ((0 , 1) ∷ []) exhausted
accepted = refl

refused : search 6 (names-at [] 4 2 (said short 4 no ∷ [])) (tree-at (right []) 4 4 2) ≡ outcome ((0 , 1) ∷ []) exhausted
refused = refl
