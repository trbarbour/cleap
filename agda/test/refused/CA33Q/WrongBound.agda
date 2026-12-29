{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33Q: names made for draws up to 3, used for draws up to 4. The pair (4 , 0) is lost.
-- expect: UnequalTerms
-- because: 0 != 4
module CA33Q.WrongBound where

open import Kics.Base
open import Kics.Runtime
open import CA31A.Stock using (yes; no)
open import CA33Q.Names
open import CA33Q.Mapped

accepted : search 6 (names-at [] 4 2 (said short 3 no ∷ [])) (tree-at [] 4 4 2) ≡ outcome ((4 , 0) ∷ (0 , 1) ∷ []) exhausted
accepted = refl

refused : search 6 (names-at [] 3 2 (said short 3 no ∷ [])) (tree-at [] 4 4 2) ≡ outcome ((4 , 0) ∷ (0 , 1) ∷ []) exhausted
refused = refl
