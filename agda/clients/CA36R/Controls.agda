{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36R, closed cases with numbers written by hand. Without a client before it: nothing is known but the single blocks, and the limits
-- say nothing. Each case tells the limits, where the count stands, how many pairs and triples were paid, and how many fours.
module CA36R.Controls where

open import Kics.Base
open import CA13H.Language using (Var ; _is_ ; _≐_ ; _≢_)
open import CA15C.Finite using (size)
open import CA27F.Union using (Block ; tuples)
open import CA29D.Controls using (by-table)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger using (Limits ; from-to ; fresh)
open import CA30R.Spend using (Question ; pair ; triple)
open import CA33D.Classes using (all-singles)
open import CA35D.Controls using (in-a-row ; four-times)
open import CA35E.Controls using (three ; x ; y ; z)
open import CA35R.Controls using (in-a-ring)
open import CA36E.Controls using (five-points ; four-and-one)
open import CA36F.Batch using (Plan ; by-frequency)
open import CA36R.Client

private variable
  j n : Nat

record Seen (n : Nat) : Set where
  constructor seen
  field
    between     : Limits
    stands      : Stand n
    pairs fours : Nat

seen-of : State n → Seen n
seen-of s = seen (limits s) (stand s) (size (paid s)) (size (answers s))

module _ (as : Family (Block j) n) where
  open Turns by-frequency as (each tuples as)

  from-nothing : List (Nat × Nat) → State n
  from-nothing gs = turns gs (begin (fresh (each tuples as)) (from-to 0 (all-singles (each tuples as))) [])

  within-these : Limits → List (Nat × Nat) → State n
  within-these k gs = turns gs (begin (fresh (each tuples as)) k [])

  count : List (Nat × Nat) → Seen n
  count gs = seen-of (from-nothing gs)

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
-- 1. x is 0, x and y agree, y and z agree, z is 0: 000 is in all four, and 7 tuples are shown. Six pairs, four triples and one four

ring : (count in-a-ring ((10 , 1) ∷ []) ≡ seen (from-to 7 7) settled 10 1) × (by-table in-a-ring ≡ 7)
ring = refl , refl

-- Without a budget for the four, and with one that is too small for the triples. A budget isn't used for the other.
too-small : (count in-a-ring ((10 , 0) ∷ []) ≡ seen (from-to 7 16) (lacks₄ (four p₁ p₂ p₃ p₄) []) 10 0)
          × (count in-a-ring ((9 , 5) ∷ []) ≡ seen (from-to 0 16) (lacks (triple p₁ p₂ p₃) []) 9 0)
too-small = refl , refl

-- In parts, and with more than is needed
in-parts : (count in-a-ring ((3 , 0) ∷ (0 , 1) ∷ (4 , 1) ∷ (3 , 0) ∷ (0 , 1) ∷ (5 , 5) ∷ []) ≡ seen (from-to 7 7) settled 10 1)
         × (count in-a-ring ((99 , 99) ∷ (99 , 99) ∷ []) ≡ seen (from-to 7 7) settled 10 1)
in-parts = refl , refl

------------------------------------------------------------------------
-- 2. Limits that meet: nothing is paid. And if the upper limit is good, the lower one meets it without the four.

nothing-to-do : seen-of (within-these in-a-ring (from-to 7 7) ((99 , 99) ∷ [])) ≡ seen (from-to 7 7) settled 0 0
nothing-to-do = refl

without-the-four : seen-of (within-these in-a-ring (from-to 4 7) ((99 , 99) ∷ [])) ≡ seen (from-to 7 7) settled 10 0
without-the-four = refl

-- In a row the four share nothing. The limit without the four is one too low, so it is paid.
row : seen-of (within-these in-a-row (from-to 4 8) ((99 , 99) ∷ [])) ≡ seen (from-to 8 8) settled 10 1
row = refl

------------------------------------------------------------------------
-- 3. Five singletons that are the same. After the five fours the five are named, and nothing more is paid. The limits are safe but not narrow:
-- 5 - 10 + 10 - 5 is 0. Only the ten pairs are paid: they tell all ten triples.

same-five : (count five-points ((99 , 5) ∷ []) ≡ seen (from-to 0 5) (too-many (five q₁ q₂ q₃ q₄ q₅)) 10 5)
          × ((count five-points ((99 , 5) ∷ (99 , 99) ∷ []) ≡ seen (from-to 0 5) (too-many (five q₁ q₂ q₃ q₄ q₅)) 10 5) × (by-table five-points ≡ 1))
same-five = refl , refl , refl

-- With four of the five
one-is-left : count five-points ((99 , 4) ∷ []) ≡ seen (from-to 0 5) (lacks₄ (four q₁ q₂ q₃ q₄) []) 10 4
one-is-left = refl

------------------------------------------------------------------------
-- 4. x is 0 twice, y is 0, z is 0, and x is 1. The last block shares nothing with the first two. Once this is known, no triple with both is
-- paid. Two of the other five triples have the same block twice, and the pairs tell them. So ten pairs and three triples are paid. All eight tuples
-- are shown.

skipped : count four-and-one ((99 , 99) ∷ []) ≡ seen (from-to 8 8) settled 13 1
skipped = refl

-- The same block four times
the-same-four : count four-times ((99 , 99) ∷ []) ≡ seen (from-to 2 2) settled 6 1
the-same-four = refl

-- No block, and one
few : (count {3} {0} tt [] ≡ seen (from-to 0 0) settled 0 0) × (count (tt , three (x is false ∷ [])) [] ≡ seen (from-to 4 4) settled 0 0)
few = refl , refl
