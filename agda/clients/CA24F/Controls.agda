{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24F, closed cases with results written by hand, and faulty jumps. Target 121 with
-- at most 120 ones and 60 twos has 61 payments at the price 180.
module CA24F.Controls where

open import Kics.Base
open import Kics.Bag using (sym; trans)
open import Kics.Runtime using (cut; exhausted)
open import CA13D.Arithmetic using (_-_; _*_; choose; _≤ᵇ_)
open import CA23M.Direct
open import CA23M.Client using (take; page; reply)
open import CA24F.Jump
open import CA24F.Right using (size; first)

-- The first page, one from the middle, exactly the last payment, one past it, far past it
pages : (jumped 0 2 121 120 60 180 ≡ reply ((0 , 60) ∷ (2 , 59) ∷ []) exhausted)
      × ((jumped 30 2 121 120 60 180 ≡ reply ((60 , 30) ∷ (62 , 29) ∷ []) exhausted)
      × ((jumped 60 5 121 120 60 180 ≡ reply ((120 , 0) ∷ []) exhausted)
      × ((jumped 61 5 121 120 60 180 ≡ reply [] exhausted)
      × (jumped 1000000 5 121 120 60 180 ≡ reply [] exhausted))))
pages = refl , refl , refl , refl , refl

-- An empty page still says whether the search is complete.
empty-pages : (jumped 3 0 121 120 60 180 ≡ reply [] exhausted)
            × ((jumped 3 0 121 120 60 179 ≡ reply [] cut)
            × ((jumped 0 5 0 4 2 6 ≡ reply [] exhausted) × (jumped 0 5 10 4 2 5 ≡ reply [] cut)))
empty-pages = refl , refl , refl , refl

-- With little fuel the list begins later, and so does every page. With the fuel 100 it has
-- 39 payments, from 38 twos on.
low-fuel : (jumped 0 1 121 120 60 100 ≡ reply ((44 , 38) ∷ []) cut)
         × ((jumped 38 2 121 120 60 100 ≡ reply ((120 , 0) ∷ []) cut) × (how-many 121 120 60 100 ≡ 39))
low-fuel = refl , refl , refl

-- The list can end because of the ones as well: 7 with three ones has (0 , 3) and (2 , 2).
ones-end : (jumped 1 9 7 3 5 8 ≡ reply ((2 , 2) ∷ []) exhausted) × ((jumped 2 9 7 3 5 8 ≡ reply [] exhausted) × (how-many 7 3 5 8 ≡ 2))
ones-end = refl , refl , refl

counts : (how-many 121 120 60 180 ≡ 61) × ((how-many 10 4 2 6 ≡ 0) × ((how-many 0 4 2 6 ≡ 0) × (how-many 5 4 2 2 ≡ 0)))
counts = refl , refl , refl , refl

-- A million places on, without a million steps
far : (pair-at 1000000 2000001 2000000 1000000 3000000 ≡ just (2000000 , 0))
    × ((pair-at 1000001 2000001 2000000 1000000 3000000 ≡ nothing) × (how-many 2000001 2000000 1000000 3000000 ≡ 1000001))
far = refl , refl , refl

------------------------------------------------------------------------
-- 1. Without the test for the last two, the subtraction stops at 0 twos. A page past the end
-- then has pairs that pay too much, unless there are too many ones.

no-end : (b n i y x : Nat) → List (Nat × Nat)
no-end b n i y x = take n (going b (y - i) (x + i * 2))

no-end-wrong : ((b n i y x : Nat) → no-end b n i y x ≡ page i n (going b y x)) → ⊥
no-end-wrong h = apart (h 4 1 2 1 0)
  where
  apart : (4 , 0) ∷ [] ≡ [] → ⊥
  apart ()

no-end-inside : no-end 4 1 1 1 0 ≡ page 1 1 (going 4 1 0)
no-end-inside = refl

-- 2. One more one for each place, as in a sum without a weight

one-each : (b n i y x : Nat) → List (Nat × Nat)
one-each b n i y x = choose (i ≤ᵇ y) (take n (going b (y - i) (x + i))) []

one-each-wrong : ((b n i y x : Nat) → one-each b n i y x ≡ page i n (going b y x)) → ⊥
one-each-wrong h = apart (h 4 1 1 2 0)
  where
  apart : (1 , 1) ∷ [] ≡ (2 , 1) ∷ [] → ⊥
  apart ()

one-each-first : one-each 4 1 0 2 0 ≡ page 0 1 (going 4 2 0)
one-each-first = refl

-- 3. The count without the bound on the ones

all-twos : (t b c m : Nat) → Nat
all-twos t b c m = at-start (start t b c m) 0 λ y x → suc y

all-twos-wrong : ((t b c m : Nat) → all-twos t b c m ≡ size (payments t b c m)) → ⊥
all-twos-wrong h = apart (h 7 3 5 8)
  where
  apart : 4 ≡ 2 → ⊥
  apart ()

all-twos-same : all-twos 121 120 60 180 ≡ size (payments 121 120 60 180)
all-twos-same = refl
