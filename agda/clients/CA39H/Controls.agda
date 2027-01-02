{-# OPTIONS --safe --cubical-compatible #-}

module CA39H.Controls where

open import Kics.Base
open import CA37G.Packed using (meet-blocks ; unknown ; state)
open import CA38R.Controls using (worse-later)
open import CA39H.Plan

summary : Plan → List Nat
summary p with Watch.observe meet-blocks p (unknown worse-later)
... | state _ l h paid e , reads = l ∷ h ∷ paid ∷ e ∷ reads ∷ []

eight : summary (last 8) ≡ 5 ∷ 7 ∷ 8 ∷ 1 ∷ 1 ∷ []
eight = refl

nine : summary (last 9) ≡ 4 ∷ 6 ∷ 9 ∷ 2 ∷ 1 ∷ []
nine = refl

each : summary (schedule fixed 0 9) ≡ 5 ∷ 6 ∷ 9 ∷ 2 ∷ 9 ∷ []
each = refl

geometric : summary (schedule double 0 9) ≡ 5 ∷ 6 ∷ 9 ∷ 2 ∷ 4 ∷ []
geometric = refl

stride : summary (schedule fixed 3 9) ≡ 5 ∷ 6 ∷ 9 ∷ 2 ∷ 3 ∷ []
stride = refl

miss : summary (schedule fixed 15 9) ≡ 4 ∷ 6 ∷ 9 ∷ 2 ∷ 1 ∷ []
miss = refl

closed : summary (schedule fixed 0 11) ≡ 6 ∷ 6 ∷ 10 ∷ 3 ∷ 10 ∷ []
closed = refl
