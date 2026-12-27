{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26S, closed cases with results written by hand, and refuted stronger claims. The
-- worths are e + 1 and m + 1: `prepare 1 2` has coins of 2 and 3.
module CA26S.Controls where

open import Kics.Base
open import Kics.Bag using (cong)
open import Kics.Runtime using (outcome; answers; cut; exhausted)
open import CA24G.Price using (price)
open import CA25L.Draws using (request₂)
open import CA26S.Line

-- 24 with 2 and 3, all bounds 12: step 3, gain 2, five solutions from (12, 0) on
two-three : prepare 1 2 24 12 12 ≡ found 12 0 2 1 4
two-three = refl

all-five : points (prepare 1 2 24 12 12) ≡ (12 , 0) ∷ (9 , 2) ∷ (6 , 4) ∷ (3 , 6) ∷ (0 , 8) ∷ []
all-five = refl

counts : (e m t b c : Nat) → List Nat → List Nat
counts e m t b c []       = []
counts e m t b c (f ∷ fs) = counted b c f (prepare e m t b c) ∷ counts e m t b c fs

-- Rising: the prices are 13, 15, 16, 17 and 17.
rising-counts : counts 1 2 24 12 12 (12 ∷ 13 ∷ 14 ∷ 15 ∷ 16 ∷ 17 ∷ 24 ∷ []) ≡ 0 ∷ 1 ∷ 1 ∷ 2 ∷ 3 ∷ 5 ∷ 5 ∷ []
rising-counts = refl

rising-new : update 12 12 14 16 (prepare 1 2 24 12 12) ≡ behind ((9 , 2) ∷ (6 , 4) ∷ [])
rising-new = refl

-- Falling, with the coin of 3 first: the last ones are the cheapest, and new ones come before.
falling-counts : counts 2 1 24 12 12 (12 ∷ 13 ∷ 14 ∷ 15 ∷ 16 ∷ 17 ∷ 24 ∷ []) ≡ 0 ∷ 1 ∷ 1 ∷ 2 ∷ 3 ∷ 5 ∷ 5 ∷ []
falling-counts = refl

falling-new : update 12 12 14 16 (prepare 2 1 24 12 12) ≡ ahead ((4 , 6) ∷ (2 , 9) ∷ [])
falling-new = refl

-- Level: 4 with 1 and 1. The two ends cost 5 and the three between them 6.
level-parts : (counts 0 0 4 4 4 (4 ∷ 5 ∷ 6 ∷ []) ≡ 0 ∷ 2 ∷ 5 ∷ []) × (update 4 4 5 6 (prepare 0 0 4 4 4) ≡ within-parts [] ((3 , 1) ∷ (2 , 2) ∷ (1 , 3) ∷ []) [])
level-parts = refl , refl

-- Equal worths above 1, and a target that they don't divide
level-others : (counts 2 2 12 4 4 (5 ∷ 6 ∷ []) ≡ 2 ∷ 5 ∷ []) × (prepare 2 2 11 4 4 ≡ none)
level-others = refl , refl

-- The review's tie: 9 with 2 and 3 and bounds 3. Both ends, nothing between, both at 4.
tie : (prepare 1 2 9 3 3 ≡ found 3 1 2 1 1) × ((counts 1 2 9 3 3 (3 ∷ 4 ∷ []) ≡ 0 ∷ 2 ∷ []) × (update 3 3 3 4 (prepare 1 2 9 3 3) ≡ behind ((3 , 1) ∷ (0 , 3) ∷ [])))
tie = refl , refl , refl

-- No solution, by the target and by the bounds; one solution, which is the first and the last
empty : (prepare 1 2 1 5 5 ≡ none) × (prepare 1 2 12 2 3 ≡ none)
empty = refl , refl

single : (prepare 1 2 5 1 1 ≡ found 1 1 2 1 0) × ((counts 1 2 5 1 1 (1 ∷ 2 ∷ []) ≡ 0 ∷ 1 ∷ []) × (counts 1 2 0 1 1 (1 ∷ 2 ∷ []) ≡ 0 ∷ 1 ∷ []))
single = refl , refl , refl

-- 4 and 6 have a common divisor: the step is 3 and not 6.
divisor : (prepare 3 5 24 9 9 ≡ found 6 0 2 1 2) × (counts 3 5 24 9 9 (13 ∷ 14 ∷ 15 ∷ 16 ∷ []) ≡ 1 ∷ 1 ∷ 3 ∷ 3 ∷ [])
divisor = refl , refl

-- A million solutions are counted at once.
far : counts 0 1 2000000 2000000 1000000 (999999 ∷ 1500000 ∷ 2000001 ∷ []) ≡ 0 ∷ 499999 ∷ 1000001 ∷ []
far = refl

------------------------------------------------------------------------
-- 1. "The linear price holds at the ends too." The last solution of the tie costs 4 and not 5.

linear : (b c x y k j i : Nat) → Set
linear b c x y k j i = price b c (point x y k j i) + (x + y + i * suc j) ≡ 2 + (b + c) + i * suc k
  where open import CA13D.Arithmetic using (_*_)

ends-not-linear : linear 3 3 3 1 2 1 1 → ⊥
ends-not-linear ()

between-linear : linear 12 12 12 0 2 1 2
between-linear = refl

-- 2. "New answers always follow the old ones."

always-behind : ((t b c f : Nat) → Σ (List (Nat × Nat)) λ vs → answers (request₂ 0 0 t b c f) ++ vs ≡ answers (request₂ 0 0 t b c (suc f))) → ⊥
always-behind h = differ (cong second (snd (h 2 2 2 3)))
  where
  second : List (Nat × Nat) → Nat
  second (_ ∷ (x , _) ∷ _) = x
  second _                 = 9
  differ : 0 ≡ 1 → ⊥
  differ ()

outer-first : (answers (request₂ 0 0 2 2 2 3) ≡ (2 , 0) ∷ (0 , 2) ∷ []) × (answers (request₂ 0 0 2 2 2 4) ≡ (2 , 0) ∷ (1 , 1) ∷ (0 , 2) ∷ [])
outer-first = refl , refl
