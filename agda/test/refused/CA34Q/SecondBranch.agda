{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34Q: nothing is said about x, which goes up to 2. So the branch x = 1 asks about y too.
-- expect: UnequalTerms
-- because: 1 != 2 of type Nat
module CA34Q.SecondBranch where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import CA31A.Stock using (yes; no)
open import CA33Q.Names using (said; short; long)
open import CA34A.Bundle using (tree-at)
open import CA34Q.Separate

accepted : (s : Supply) → search 9 (separate-names s 2 7 0 2 (said short 1 no ∷ said short 2 yes ∷ said long 1 no ∷ [])) (tree-at s 2 7 0)
                        ≡ as-meant (said short 1 no ∷ said short 2 yes ∷ said long 1 no ∷ []) 2 7 0 9
accepted s = one-branch (said short 1 no ∷ said short 2 yes ∷ said long 1 no ∷ []) 2 7 0 2 9 s (inl refl)

refused : (s : Supply) → search 9 (separate-names s 2 7 0 2 (said long 1 no ∷ [])) (tree-at s 2 7 0) ≡ as-meant (said long 1 no ∷ []) 2 7 0 9
refused s = one-branch (said long 1 no ∷ []) 2 7 0 2 9 s (inl refl , inl refl , inr refl)
