{-# OPTIONS --safe --cubical-compatible #-}

-- The spare fuel of a pair is that of a second search with the whole limit.
-- expect: UnequalTerms
-- because: 0 != 1 of type Nat
module CA22N.FreshLimitTrace where

open import Kics.Base
open import Kics.Runtime
open import Kics.Types
open import CA13I.Replay using (Trace ; spare)
open import CA22N.Bridge
open import CA22N.Queries
open import CA22N.Controls

map-spare : {A : Set} → List (Trace A) → List Nat
map-spare []       = []
map-spare (x ∷ xs) = spare x ∷ map-spare xs

accepted : map-spare (answers (source-traces (verdict loose) 2 [] (value loose 1))) ≡ 0 ∷ 0 ∷ []
accepted = refl

refused : map-spare (answers (source-traces (verdict loose) 2 [] (value loose 1))) ≡ 1 ∷ 1 ∷ []
refused = refl
