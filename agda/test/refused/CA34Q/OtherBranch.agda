{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34Q: "y isn't 1" by the name that it has in the branch x = 1. The row of x = 2 and y = 2
-- is lost.
-- expect: UnequalTerms
-- because: [] != (4 , 0) ∷ []
module CA34Q.OtherBranch where

open import Kics.Base
open import Kics.Runtime
open import CA34A.Bundle using (tree-at)
open import CA34Q.Fails using (not-1)
open import CA34Q.Separate

accepted : search 9 (separate-names [] 2 7 0 2 not-1) (tree-at [] 2 7 0) ≡ outcome ((4 , 0) ∷ []) exhausted
accepted = refl

refused : search 9 (separate-names [] 2 7 0 1 not-1) (tree-at [] 2 7 0) ≡ outcome ((4 , 0) ∷ []) exhausted
refused = refl
