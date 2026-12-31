{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36E, closed cases with numbers written by hand: four blocks that share a tuple, five of which some four share nothing,
-- five that are the same, fours that are lacking, and families of fewer than five.
module CA36E.Controls where

open import Kics.Base
open import CA13H.Language using (Var ; _is_ ; _≐_ ; _≢_)
open import CA15C.Finite using (size)
open import CA27F.Union using (Block ; tuples)
open import CA29D.Controls using (by-table)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger using (Ledger ; from-to)
open import CA30R.Spend using (Question ; triple)
open import CA32P.Escape using (six-pairs ; four-triples)
open import CA33D.Controls using (known-with ; unchecked)
open import CA35D.Controls using (in-a-row ; four-times ; triangle) renaming (said to said-before)
open import CA35D.Triples using (uncovered) renaming (Verdict to Verdict₃ ; lacking to lacking₃)
open import CA35E.Controls using (three ; x ; y ; z)
open import CA35R.Controls using (in-a-ring)
open import CA35R.Quadruples using (verdict-with)
open import CA36E.Quads

private variable
  j n : Nat

private
  lacks : Verdict₃ n → List (Question n)
  lacks (lacking₃ q qs) = q ∷ qs
  lacks _               = []

-- All pairs and triples that are needed have answers.
answered : Family (Block j) n → Ledger n
answered as = known-with as (lacks (verdict-with (λ _ → []) (each tuples as) (known-with as [])))

candidates : Family (Block j) n → List (Four n)
candidates as = uncovered-in (each tuples as) (answered as) (all-groups (answered as))

-- The verdict with these answers for fours, and the lower limit
said : Family (Block j) n → Answers n → Verdict n × Nat
said as st = verdict (each tuples as) (answered as) st , at-least (each tuples as) (answered as) st

in-full : Family (Block j) n → Verdict n × Nat
in-full as = said as (solve-all as (candidates as))

number₅ : Verdict n → Maybe Nat
number₅ (number-is u) = just u
number₅ _             = nothing

private
  p₁ p₂ p₃ p₄ : Var 4
  p₄ = inl tt
  p₃ = inr (inl tt)
  p₂ = inr (inr (inl tt))
  p₁ = inr (inr (inr (inl tt)))

  q₁ q₂ q₃ q₄ q₅ : Var 5
  q₅ = inl tt
  q₄ = inr p₄
  q₃ = inr p₃
  q₂ = inr p₂
  q₁ = inr p₁

------------------------------------------------------------------------
-- 1. x is 0, x and y agree, y and z agree, z is 0: 000 is in all four. CA35D stops, and its formula says 8. With the four it is 7. The same block
-- four times is counted once.

ring : (said-before in-a-ring (six-pairs ++ four-triples) ≡ uncovered (four p₁ p₂ p₃ p₄) []) × ((unchecked in-a-ring ≡ 8) × ((in-full in-a-ring ≡ (number-is 7 , 7)) × (by-table in-a-ring ≡ 7)))
ring = refl , refl , refl , refl

the-same-four : (in-full four-times ≡ (number-is 2 , 2)) × (by-table four-times ≡ 2)
the-same-four = refl , refl

------------------------------------------------------------------------
-- 2. Without an answer for the four the smallest triple stands in for it. In the ring that is the number itself. In a row the
-- four share nothing, and the limit is one too low. An answer for the same four in another order isn't found.

lacking-one : (said in-a-ring [] ≡ (lacking₄ (four p₁ p₂ p₃ p₄) [] , 7)) × ((said in-a-row [] ≡ (lacking₄ (four p₁ p₂ p₃ p₄) [] , 7)) × (in-full in-a-row ≡ (number-is 8 , 8)))
lacking-one = refl , refl , refl

another-order : said in-a-row (solve-all in-a-row (four p₄ p₃ p₂ p₁ ∷ [])) ≡ (lacking₄ (four p₁ p₂ p₃ p₄) [] , 7)
another-order = refl

-- What safe limits become, with the four and without it
limits : (closed-by (fst (in-full in-a-row)) (snd (in-full in-a-row)) (from-to 4 9) ≡ from-to 8 8) × ((closed-by (fst (said in-a-row [])) (snd (said in-a-row [])) (from-to 4 9) ≡ from-to 7 9)
       × (closed-by (fst (said in-a-row [])) 7 (from-to 8 9) ≡ from-to 8 9))
limits = refl , refl , refl

------------------------------------------------------------------------
-- 3. Five singletons that are the same. The sums are 5 + 10 and 10 + 5, so the formula says 0. The five are named, and 0 is still a safe limit.

private
  point : Block 3
  point = three (x is false ∷ y is false ∷ z is false ∷ [])

four-points : Family (Block 3) 4
four-points = (((tt , point) , point) , point) , point

five-points : Family (Block 3) 5
five-points = four-points , point

the-same-five : (in-full five-points ≡ (five-share (five q₁ q₂ q₃ q₄ q₅) [] , 0)) × ((by-table five-points ≡ 1) × (in-full four-points ≡ (number-is 1 , 1)))
the-same-five = refl , refl , refl

------------------------------------------------------------------------
-- 4. Five blocks: x is 0 twice, y is 0, z is 0, and x is 1. The first four share 000. The last one shares nothing with the first two, so
-- no other four are candidates. All eight tuples are shown.

four-and-one : Family (Block 3) 5
four-and-one = ((((tt , three (x is false ∷ [])) , three (x is false ∷ [])) , three (y is false ∷ [])) , three (z is false ∷ [])) , three (x is true ∷ [])

repeated : (candidates four-and-one ≡ four q₁ q₂ q₃ q₄ ∷ []) × ((in-full four-and-one ≡ (number-is 8 , 8)) × (by-table four-and-one ≡ 8))
repeated = refl , refl , refl

-- The ring, and y is 0: 000 is in all five. 101 was in none of the ring, and now it is shown.
through-one : Family (Block 3) 5
through-one = in-a-ring , three (y is false ∷ [])

all-five : (fst (in-full through-one) ≡ five-share (five q₁ q₂ q₃ q₄ q₅) []) × (by-table through-one ≡ 8)
all-five = refl , refl

-- The same first two, then x and z agree, y and z differ, and a block that shows everything. The first four share nothing. All
-- other fours share something, so of these five only one four has the answer zero.
one-is-zero : Family (Block 3) 5
one-is-zero = ((((tt , three (x is false ∷ [])) , three (y is false ∷ [])) , three (x ≐ z ∷ [])) , three (y ≢ z ∷ [])) , three []

only-one : (size (candidates one-is-zero) ≡ 5) × ((in-full one-is-zero ≡ (number-is 8 , 8)) × (by-table one-is-zero ≡ 8))
only-one = refl , refl , refl

------------------------------------------------------------------------
-- 5. Fewer than five, and CA35D's own case

few : (in-full {3} {0} tt ≡ (number-is 0 , 0)) × ((in-full (tt , point) ≡ (number-is 1 , 1)) × (in-full ((tt , point) , point) ≡ (number-is 1 , 1)))
few = refl , refl , refl

as-before : (candidates triangle ≡ []) × (said triangle [] ≡ (number-is 4 , 4))
as-before = refl , refl

-- Pairs and triples come before fours. All that is lacking is told, and there is no limit yet.
pairs-only : (verdict (each tuples in-a-ring) (known-with in-a-ring six-pairs) [] ≡ lacking (triple p₂ p₃ p₄) (triple p₁ p₃ p₄ ∷ triple p₁ p₂ p₄ ∷ triple p₁ p₂ p₃ ∷ []))
           × (at-least (each tuples in-a-ring) (known-with in-a-ring six-pairs) [] ≡ 0)
pairs-only = refl , refl
