{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28L: small cases that compute, and simpler rules that fail.
module CA28L.Controls where

open import Kics.Base
open import Kics.Runtime using (Outcome; outcome; answers; status; exhausted; cut)
open import CA11H.Workload using (tied) renaming (result to change)
open import CA23N.Query using () renaming (result to numbers)
open import CA24G.Price using (price)
open import CA25L.Draws using (request₂)
open import CA26S.Line using (prepare; points)
open import CA28L.Least
open import CA28L.Right using (given)

-- The least fuels for 0, 1, 2, … solutions, up to one more than there are
upto : (Nat → Maybe Nat) → Nat → List (Maybe Nat)
upto f n = from 0 n
  where
  from : Nat → Nat → List (Maybe Nat)
  from i zero    = []
  from i (suc n) = f i ∷ from (suc i) n

fuels : (e m t b c n : Nat) → List (Maybe Nat)
fuels e m t b c = upto (least e m b c (prepare e m t b c))

prices : (b c : Nat) → List (Nat × Nat) → List Nat
prices b c []       = []
prices b c (v ∷ vs) = price b c v ∷ prices b c vs

-- 24 with 2 and 3, bounds 12: the prices rise by one, and the last two are the same.
rising : (prices 12 12 (points (prepare 1 2 24 12 12)) ≡ 13 ∷ 15 ∷ 16 ∷ 17 ∷ 17 ∷ [])
       × (fuels 1 2 24 12 12 7 ≡ just 0 ∷ just 13 ∷ just 15 ∷ just 16 ∷ just 17 ∷ just 17 ∷ nothing ∷ [])
rising = refl , refl

-- The coin of 3 first: the same fuels, read from the other end
falling : (prices 12 12 (points (prepare 2 1 24 12 12)) ≡ 17 ∷ 17 ∷ 16 ∷ 15 ∷ 13 ∷ [])
        × (fuels 2 1 24 12 12 7 ≡ just 0 ∷ just 13 ∷ just 15 ∷ just 16 ∷ just 17 ∷ just 17 ∷ nothing ∷ [])
falling = refl , refl

-- Equal worths: 4 with 1 and 1. The two ends are the cheapest, and all between come together.
even : (prices 4 4 (points (prepare 0 0 4 4 4)) ≡ 5 ∷ 6 ∷ 6 ∷ 6 ∷ 5 ∷ [])
     × (fuels 0 0 4 4 4 7 ≡ just 0 ∷ just 5 ∷ just 5 ∷ just 6 ∷ just 6 ∷ just 6 ∷ nothing ∷ [])
even = refl , refl

-- One end alone is cheap: 4 with 1 and 1 where at most 3 ones are allowed, and the other way.
one-end : (prices 3 4 (points (prepare 0 0 4 3 4)) ≡ 5 ∷ 5 ∷ 5 ∷ 4 ∷ [])
        × ((fuels 0 0 4 3 4 6 ≡ just 0 ∷ just 4 ∷ just 5 ∷ just 5 ∷ just 5 ∷ nothing ∷ [])
        × (fuels 0 0 4 4 3 6 ≡ just 0 ∷ just 4 ∷ just 5 ∷ just 5 ∷ just 5 ∷ nothing ∷ []))
one-end = refl , refl , refl

-- 4 and 6 have a common divisor.
divisor : fuels 3 5 24 9 9 4 ≡ just 0 ∷ just 13 ∷ just 15 ∷ just 15 ∷ []
divisor = refl

-- The review's tie, 9 with 2 and 3 and bounds 3: both at 4
tie : fuels 1 2 9 3 3 4 ≡ just 0 ∷ just 4 ∷ just 4 ∷ nothing ∷ []
tie = refl

-- No solution, one solution, and the target 0, whose solution needs the whole fuel
few : (fuels 1 2 1 5 5 2 ≡ just 0 ∷ nothing ∷ []) × ((fuels 1 2 5 1 1 3 ≡ just 0 ∷ just 2 ∷ nothing ∷ []) × (fuels 0 1 0 3 2 3 ≡ just 0 ∷ just 5 ∷ nothing ∷ []))
few = refl , refl , refl

-- A line of 500,001 solutions: no walk
far : least 0 1 1000000 1000000 (prepare 0 1 1000000 1000000 1000000) 400000 ≡ just 1400001
far = refl

------------------------------------------------------------------------
-- The fuel is tight, on the generated search: 4 with ones and twos

tight : (fuels 0 1 4 4 2 5 ≡ just 0 ∷ just 3 ∷ just 5 ∷ just 5 ∷ nothing ∷ [])
      × ((change tied 4 4 2 2 ≡ outcome [] cut) × (change tied 4 4 2 3 ≡ outcome ((4 , 0) ∷ []) cut))
tight = refl , refl , refl

-- The last solution isn't the end. All three are there at 5, and the search ends at 6.
last-and-end : (last-one 0 1 4 2 (prepare 0 1 4 4 2) ≡ just 5)
             × ((change tied 4 4 2 5 ≡ outcome ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ []) cut) × (change tied 4 4 2 6 ≡ outcome ((4 , 0) ∷ (2 , 1) ∷ (0 , 2) ∷ []) exhausted))
last-and-end = refl , refl , refl

-- The review's case, x + y = 3 with bounds 4: the ends at 6, the others at 7, the status at 8
review : (fuels 0 0 3 4 4 5 ≡ just 0 ∷ just 6 ∷ just 6 ∷ just 7 ∷ just 7 ∷ [])
       × ((numbers 3 4 4 6 ≡ outcome ((3 , 0) ∷ (0 , 3) ∷ []) cut)
       × ((numbers 3 4 4 7 ≡ outcome ((3 , 0) ∷ (2 , 1) ∷ (1 , 2) ∷ (0 , 3) ∷ []) cut)
       × (numbers 3 4 4 8 ≡ outcome ((3 , 0) ∷ (2 , 1) ∷ (1 , 2) ∷ (0 , 3) ∷ []) exhausted)))
review = refl , refl , refl , refl

------------------------------------------------------------------------
-- Simpler rules

-- The first solution in the order of the search costs 17 if prices fall. The cheapest one, at
-- 13, comes last.
first-in-order : (cost 2 1 12 12 8 0 1 2 0 ≡ 17) × (given 2 1 24 12 12 13 ≡ 1)
first-in-order = refl , refl

-- The same rule for equal worths: the second solution costs 6 there, and 5 is enough for two.
second-in-order : (cost 0 0 4 4 4 0 0 0 1 ≡ 6) × (given 0 0 4 4 4 5 ≡ 2)
second-in-order = refl , refl

-- An extra unit for each solution, as inside a rising line, is wrong at its ends: the last
-- step costs nothing and the first one two.
ends-differ : prices 12 12 (points (prepare 1 2 24 12 12)) ≡ 13 ∷ 14 ∷ 15 ∷ 16 ∷ 17 ∷ [] → ⊥
ends-differ ()
