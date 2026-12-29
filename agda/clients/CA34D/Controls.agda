{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34D, closed cases with numbers written by hand: the parity families, a 0 that is forced with no
-- empty triple, a number that no four blocks share, and questions with repetitions.
module CA34D.Controls where

open import Kics.Base
open import CA15C.Finite using (size)
open import CA23S.Lists using (both-ways)
open import CA29D.Forest using (at)
open import CA30R.Ledger
open import CA30R.Spend using (pair ; triple)
open import CA31D.Controls using (even-sum ; odd-sum)
open import CA31R.Tight using (three-first ; module Blocks)
open import CA32P.Escape using (p₁ ; p₂ ; p₃ ; p₄)
open import CA33E.Controls using (each-three ; after ; with-two-more)
open import CA33E.Interval
open import CA33E.Tight
open import CA34D.Finite using (elements)
open import CA34D.Right
open import CA34D.Same
open import CA34D.Sets using (four-sets)

-- How many elements the four sets show together, and what all fourteen numbers of them are
union-size : Regions → Nat
union-size r = size (fst (OfSets.union (four-sets r)))

numbers-with : Regions → Proper
numbers-with r = OfSets.numbers-of (four-sets r)

------------------------------------------------------------------------
-- 1. CA31D's parity families. The unions have 7 and 8 tuples, and the ten shared numbers are the same. For
-- either one there are sets with its numbers and a union of 7, and others with 8.

parity : Proper
parity = proper 4 4 4 4 2 2 2 2 2 2 1 1 1 1

both-sets : ((numbers-with (regions parity 1) ≡ parity) × (union-size (regions parity 1) ≡ 7))
          × ((numbers-with (regions parity 0) ≡ parity) × (union-size (regions parity 0) ≡ 8))
both-sets = (refl , refl) , refl , refl

-- So CA31R's client can't exclude 7 for the blocks with 8 tuples, nor 8 for those with 7. It ends as it must.
seven : Attainable (OfBlocks.C odd-sum) 7
seven = OfBlocks.each-attained odd-sum 1 (tt , tt)

eight : Attainable (OfBlocks.C even-sum) 8
eight = OfBlocks.each-attained even-sum 0 (tt , tt)

ends : (Blocks.after-parts three-first nothing (10 ∷ []) even-sum ≡ from-to 7 8) × (Blocks.after-parts three-first nothing (10 ∷ []) odd-sum ≡ from-to 7 8)
ends = refl , refl

-- The number of all four isn't one of the fourteen. With this question the 8 is excluded.
with-fourfold : fst (after 1 even-sum) ≡ from-to 7 7
with-fourfold = refl

------------------------------------------------------------------------
-- 2. One element for each three of four sets. The numbers force 0 for all four, and no triple is empty.

forced-sets : (numbers-with each-three ≡ proper 3 3 3 3 2 2 2 2 2 2 1 1 1 1) × (union-size each-three ≡ 4)
forced-sets = refl , refl

-- The first set has one element of each of its three triples.
first-set : size (fst (elements (at (four-sets each-three) p₁))) ≡ 3
first-set = refl

only-four : (u : Nat) → Attainable (counted each-three) u → u ≡ 4
only-four u a = both-ways u 4 (snd b) (fst b)
  where b = attained-inside (counted each-three) u a

------------------------------------------------------------------------
-- 3. Even sums with two more names. Four sets with these numbers can share 3 elements. Four blocks can't,
-- since a block shows 0 or a power of 2 tuples.

three-shared : (numbers-with (regions with-two-more 3) ≡ with-two-more) × (union-size (regions with-two-more 3) ≡ 29)
three-shared = refl , refl

------------------------------------------------------------------------
-- 4. Which number is the answer: the order and repetitions don't matter.

different : Proper
different = proper 10 11 12 13 20 21 22 23 24 25 30 31 32 33

which-number : ((answer-from different (triple p₄ p₁ p₂) ≡ 31) × (answer-from different (triple p₃ p₂ p₃) ≡ 23))
             × ((answer-from different (pair p₄ p₃) ≡ 25) × (answer-from different (pair p₂ p₂) ≡ 11))
which-number = (refl , refl) , refl , refl
