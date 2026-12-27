{-# OPTIONS --safe --cubical-compatible #-}

-- The answers of the two sides may not be left in heaps. The caller asked for the row with y true first. If it asks for the other one first, the heaps are in its order.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA30H.Heaped where

open import Kics.Base
open import CA20C.Controls using (x ; y)
open import CA27P.Controls using (two-keys ; turns)
open import CA30H.Controls

accepted : heaped 2 (x , y , tt) [] 2 turns y (two-keys false false ∷ two-keys false true ∷ []) ≡ in-place 2 (x , y , tt) [] 2 turns (two-keys false false ∷ two-keys false true ∷ [])
accepted = refl

refused : heaped 2 (x , y , tt) [] 2 turns y (two-keys false true ∷ two-keys false false ∷ []) ≡ in-place 2 (x , y , tt) [] 2 turns (two-keys false true ∷ two-keys false false ∷ [])
refused = refl
