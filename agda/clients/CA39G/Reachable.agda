{-# OPTIONS --safe --cubical-compatible #-}

-- Keep the closed computations with the actual ledger separate.
module CA39G.Reachable where

open import Kics.Base
open import CA30R.Ledger using (from-to)
open import CA38R.First using (without; with-cap)
open import CA39G.Controls

two-regions : regions-at 20 ≡ 2
two-regions = refl

-- 11 client solves leave the nine intended for the experiment.
-- The client already knows the exact number, so none can be paid.
without-nine : probe without 20 ≡ (from-to 8 8 , 11 , 0)
without-nine = refl

with-nine : probe with-cap 20 ≡ (from-to 8 8 , 11 , 0)
with-nine = refl

-- With smaller credit the cap really changes an endpoint.
uncapped : probe without 8 ≡ (from-to 8 9 , 8 , 0)
uncapped = refl

capped : probe with-cap 8 ≡ (from-to 8 8 , 8 , 0)
capped = refl
