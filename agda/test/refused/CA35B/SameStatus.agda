{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35B: a name and the guard with the same meaning, but one unit of fuel is enough for the name
-- only.
-- expect: UnequalTerms
-- because: exhausted != cut
module CA35B.SameStatus where

open import Kics.Base
open import Kics.Runtime
open import CA31A.Stock using (no)
open import CA34A.Asked using (y-below-x; names-at)
open import CA34A.Bundle using (tree-at)
open import CA35B.Guarded using (except-at)

accepted : search 2 (names-at [] 1 0 ((y-below-x 0 , no) ∷ [])) (tree-at [] 1 9 0) ≡ search 2 [] (except-at [] 1 9 0 1 1)
accepted = refl

refused : search 1 (names-at [] 1 0 ((y-below-x 0 , no) ∷ [])) (tree-at [] 1 9 0) ≡ search 1 [] (except-at [] 1 9 0 1 1)
refused = refl
