{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35F, what computes, second part: the number of a union of four blocks, with CA33E's interval. The pairs and triples are
-- solved once. From each triple its number is taken, and what is kept of it (Solved.agda) stays at hand. If the interval has more than one number,
-- the question for all four is a restriction of the fourth block to one of the four triples, and not a fresh join of all four blocks.
module CA35F.Fourth where

open import Kics.Base
open import CA13D.Arithmetic using (_≤ᵇ_ ; _*_ ; choose)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA30R.Ledger using (highest)
open import CA31E.Resume using (meets)
open import CA33E.Interval
open import CA35F.Solved

private variable
  j : Nat

-- Which of the four triples is used for the last question
data Use : Set where
  first-three fewest most least-work : Use      -- those with the fewest and the most free bits, and the one that leaves the least to do

-- A solved triple, and the block that isn't in it
record Part (j : Nat) : Set where
  constructor part
  field
    three : Maybe (Solved j)
    other : Block j
open Part public

-- An empty triple has none, and is even better than one tuple.
weight : Maybe (Solved j) → Nat
weight nothing  = 0
weight (just S) = suc (free S)

bits work : Part j → Nat
bits p = weight (three p)
work p = by (three p) (other p)
  where
  long : {A : Set} → List A → Nat
  long []       = 0
  long (_ ∷ xs) = suc (long xs)

  -- Each condition of the restricted block goes along the free bits and the names of the block.
  by : Maybe (Solved j) → Block j → Nat
  by nothing  _              = 0
  by (just S) (block w _ ds) = suc ((free S + w) * suc (long ds))

lighter heavier : (Part j → Nat) → Part j → Part j → Part j
lighter m p q = choose (m p ≤ᵇ m q) p q
heavier m p q = choose (m p ≤ᵇ m q) q p

among : Use → (p q r s : Part j) → Part j
among first-three p q r s = p
among fewest      p q r s = lighter bits p (lighter bits q (lighter bits r s))
among most        p q r s = heavier bits p (heavier bits q (heavier bits r s))
among least-work  p q r s = lighter work p (lighter work q (lighter work r s))

shared-by-four : Part j → Nat
shared-by-four p = with-solved (three p) (other p)

------------------------------------------------------------------------

record Answer : Set where
  constructor answer
  field
    union : Nat
    asked : Bool      -- was the question for all four needed?
open Answer public

-- The interval, and then the question if it has more than one number
settled-if : Proper → Nat → Bool → Answer
settled-if c q true  = answer (union-with c (highest (four-limits c))) false
settled-if c q false = answer (union-with c q) true

settled : Proper → Nat → Answer
settled c q = settled-if c q (meets (four-limits c))

module _ (a b c e : Block j) where

  -- With the numbers of the triples abc, abe, ace and bce
  numbers-with : (abc abe ace bce : Nat) → Proper
  numbers-with = proper (tuples a) (tuples b) (tuples c) (tuples e) (tuples (joint a b)) (tuples (joint a c)) (tuples (joint a e)) (tuples (joint b c)) (tuples (joint b e)) (tuples (joint c e))

  -- As CA33E does it: ten numbers, and a fresh join of all four
  afresh : Answer
  afresh = settled (numbers-with (tuples (joint (joint a b) c)) (tuples (joint (joint a b) e)) (tuples (joint (joint a c) e)) (tuples (joint (joint b c) e))) (tuples (joint (joint (joint a b) c) e))

  reusing : Use → Answer
  reusing use = by (solve-block (joint (joint a b) c)) (solve-block (joint (joint a b) e)) (solve-block (joint (joint a c) e)) (solve-block (joint (joint b c) e))
    where
    by : (abc abe ace bce : Maybe (Solved j)) → Answer
    by abc abe ace bce = settled (numbers-with (number-of abc) (number-of abe) (number-of ace) (number-of bce))
                                 (shared-by-four (among use (part abc e) (part abe c) (part ace b) (part bce a)))
