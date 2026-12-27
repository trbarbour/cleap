{-# OPTIONS --safe --cubical-compatible #-}

-- The replay must start with the earlier decisions. Without them y is paid for again: it is on the route, and the one unit of fuel is spent before x is drawn. If nothing was decided before, the replays agree.
-- expect: UnequalTerms
-- because: true != false of type Bool
module CA29G.Forgotten where

open import Kics.Base
open import CA20C.Controls using (x ; y)
open import CA27P.Controls using (two-keys)
open import CA29G.Route
open import CA29G.Controls

accepted : forgotten 2 (x , y , tt) [] 2 equal-values (two-keys false true) ≡ replayed 2 (x , y , tt) [] 2 equal-values (two-keys false true)
accepted = refl

refused : forgotten 2 (x , y , tt) ((y , true) ∷ []) 1 equal-values (two-keys false true) ≡ replayed 2 (x , y , tt) ((y , true) ∷ []) 1 equal-values (two-keys false true)
refused = refl
