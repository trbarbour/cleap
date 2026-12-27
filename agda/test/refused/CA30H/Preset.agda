{-# OPTIONS --safe --cubical-compatible #-}

-- The rows may not be taken as decided before the search. With one unit of fuel the second path is cut. With its row preset it returns 7. If the row was in fact decided before, both are the same.
-- expect: UnequalTerms
-- because: [] !=
module CA30H.Preset where

open import Kics.Base
open import CA20C.Controls using (x ; y)
open import CA27P.Controls using (two-keys)
open import CA29G.Controls using (equal-values)
open import CA30H.Batch
open import CA30H.Controls

accepted : preset 2 (x , y , tt) ((x , false) ∷ (y , true) ∷ []) 1 equal-values (two-keys false true ∷ []) ≡ replays 2 (x , y , tt) ((x , false) ∷ (y , true) ∷ []) 1 equal-values (two-keys false true ∷ [])
accepted = refl

refused : preset 2 (x , y , tt) [] 1 equal-values (two-keys false false ∷ two-keys false true ∷ []) ≡ replays 2 (x , y , tt) [] 1 equal-values (two-keys false false ∷ two-keys false true ∷ [])
refused = refl
