{-# OPTIONS --safe --cubical-compatible #-}

-- At fuel 2 the last path has not failed. It was stopped, and one of its rows succeeds later.
-- expect: UnequalTerms
-- because: halted != lost of type Kind Nat
module CA20C.StoppedAsFailed where

open import Kics.Base
open import CA19B.Plan using (tree)
open import CA20C.Ends
open import CA20C.Controls

accepted : ends 2 [] (tree mixed) ≡ ((x , false) ∷ [] , lost) ∷ ((x , true) ∷ (y , false) ∷ [] , won 2) ∷ ((x , true) ∷ (y , true) ∷ [] , halted) ∷ []
accepted = refl

refused : ends 2 [] (tree mixed) ≡ ((x , false) ∷ [] , lost) ∷ ((x , true) ∷ (y , false) ∷ [] , won 2) ∷ ((x , true) ∷ (y , true) ∷ [] , lost) ∷ []
refused = refl
