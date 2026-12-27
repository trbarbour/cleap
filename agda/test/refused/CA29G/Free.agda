{-# OPTIONS --safe --cubical-compatible #-}

-- The row that was found isn't a decision that was made before the search. Taken as one, it makes every draw free, and the route is empty. Here the search draws y and then x. If both were in fact decided before, the replays agree.
-- expect: UnequalTerms
-- because: [] !=
module CA29G.Free where

open import Kics.Base
open import CA20C.Controls using (x ; y)
open import CA27P.Controls using (two-keys)
open import CA29G.Route
open import CA29G.Controls

accepted : free 2 (x , y , tt) ((x , false) ∷ (y , true) ∷ []) 2 equal-values (two-keys false true) ≡ replayed 2 (x , y , tt) ((x , false) ∷ (y , true) ∷ []) 2 equal-values (two-keys false true)
accepted = refl

refused : free 2 (x , y , tt) [] 2 equal-values (two-keys false true) ≡ replayed 2 (x , y , tt) [] 2 equal-values (two-keys false true)
refused = refl
