{-# OPTIONS --safe --cubical-compatible #-}

-- The branches are taken in the other order.
-- expect: UnequalTerms
-- because: true != false of type Bool
module CA19B.LateFirst where

open import Kics.Base
open import Kics.Bag using (cong)
open import Kics.Runtime
open import CA14C.Program
open import CA14C.Project using (size)
open import CA15A.Solve using (by-store)
open import CA18D.Word using (need)
open import CA19B.Told
open import CA19B.Plan
open import CA19B.Words
open import CA19B.Table
open import CA19B.Controls

accepted : all-observed 2 [] (branches words) ≡ search 2 [] (tree words)
accepted = refl

refused : all-observed 2 [] (map (via a true) (branches (block 1 (b , tt) [] λ ρ → true ∷ fst ρ ∷ [])) ++ map (via a false) (branches (block 0 tt [] λ _ → false ∷ []))) ≡ search 2 [] (tree words)
refused = refl
