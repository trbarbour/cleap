{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28A, closed cases with numbers written by hand.
module CA28A.Controls where

open import Kics.Base
open import Kics.Runtime using (Decisions ; Status ; exhausted ; cut)
open import CA14C.Program using (Keys ; Bits ; Guards ; var ; bit ; _≐_ ; _≠_)
open import CA15C.Finite using (size)
open import CA18D.Word using (need)
open import CA19B.Plan using (Plan ; block ; split)
open import CA19B.Told using (told ; solved)
open import CA20C.Controls using (x ; y ; z)
open import CA23G.Reader using (read ; ends)
import CA26E.Pairs as Before

-- Conditions before, conditions now, and the price
numbers : (n : Nat) → Decisions → Keys n → Nat × (Nat × Nat)
numbers n δ ks = size (Before.told n δ ks) , size (told n δ ks) , need n δ ks

four-times different : Keys 4
four-times = x , x , x , x , tt
different  = x , y , z , (true ∷ true ∷ []) , tt

fewer : (numbers 4 [] four-times ≡ (6 , 3 , 1)) × (numbers 4 ((x , true) ∷ []) four-times ≡ (10 , 4 , 0)) × (numbers 4 [] different ≡ (0 , 0 , 4))
fewer = refl , refl , refl

-- The bit of a decided key is told once, at its first place. The others are linked to that.
decided-key : told 3 ((x , true) ∷ []) (x , y , x , tt) ≡ (var (inl tt) ≐ bit true) ∷ (var (inl tt) ≐ var (inr (inr (inl tt)))) ∷ []
decided-key = refl

-- A guard against a repeated key: no row, and still its price
against : Guards 3
against = var (inl tt) ≠ var (inr (inr (inl tt))) ∷ []

opposite : (solved 3 [] (x , y , x , tt) against ≡ []) × (size (solved 3 [] (x , y , z , tt) against) ≡ 4)
         × (read 2 [] (block 3 (x , y , x , tt) against λ ρ → ρ) 9 ≡ []) × (ends 2 [] (block 3 (x , y , x , tt) against λ ρ → ρ) ≡ exhausted)
         × (ends 1 [] (block 3 (x , y , x , tt) against λ ρ → ρ) ≡ cut)
opposite = refl , refl , refl , refl , refl

-- x is drawn by the route, and again in each block. False: x, y, y. True: y, x, x.
again : Plan (List Bool)
again = split x (block 3 (x , y , y , tt) [] λ { (a , b , c , _) → a ∷ b ∷ c ∷ [] }) (block 3 (y , x , x , tt) [] λ { (a , b , c , _) → a ∷ b ∷ c ∷ [] })

all-four : (read 2 [] again 9 ≡ (false ∷ false ∷ false ∷ []) ∷ (false ∷ true ∷ true ∷ []) ∷ (false ∷ true ∷ true ∷ []) ∷ (true ∷ true ∷ true ∷ []) ∷ [])
         × (ends 2 [] again ≡ exhausted) × (read 1 [] again 9 ≡ []) × (ends 1 [] again ≡ cut)
         × (read 1 ((x , true) ∷ []) again 1 ≡ (false ∷ true ∷ true ∷ []) ∷ [])
all-four = refl , refl , refl , refl , refl
