{-# OPTIONS --safe --cubical-compatible #-}

-- The keys of a path in the order of the word are not enough: a key that is skipped must not be open.
-- expect: UnequalTerms
-- because: CA20C.Order.first-open 3 xyz ((false ∷ [] , false) ∷ []) ≡
module CA20C.SkippedKey where

open import Kics.Base
open import CA19B.Plan using (tree)
open import CA20C.Order using (Ordered)
open import CA20C.Controls

accepted : Ordered 3 (x , z , y , tt) [] (tree skipping)
accepted = refl , (refl , tt , tt) , (refl , tt , tt)

refused : Ordered 3 xyz [] (tree skipping)
refused = refl , (refl , tt , tt) , (refl , tt , tt)
