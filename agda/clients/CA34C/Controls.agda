{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34C, closed cases with results written by hand. As in CA33C: a run of 6 from up to 6
-- short pieces and one long one, which takes 3 + q.
module CA34C.Controls where

open import Kics.Base
open import Kics.Runtime
open import CA18B.Syntax using (Sum; at; _⊕_)
open import CA31A.Stock using (start; numbers)
open import CA32B.Dispatch using (for-x; for-y; ordinary-after)
open import CA33C.Written using (Five; uses; terms; ask-own)
open import Meaning.Demand using (here)
open import CA34C.Balanced
open import CA34C.Equal

private
  y : Sum Five
  y = at here

  asked : (q fuel : Nat) → Outcome (Nat × Nat)
  asked = ask-balanced 9 6 6 1

  after : (q fuel : Nat) → Decisions → Outcome (Nat × Nat)
  after = ask-balanced-after 9 6 6 1

------------------------------------------------------------------------
-- 1. The sums themselves, for 1 to 5 uses, and how many sums are on the way down

shapes : (many 0 0 ≡ y) × (many 1 1 ≡ y ⊕ y) × (many 2 2 ≡ y ⊕ (y ⊕ y)) × (many 3 3 ≡ (y ⊕ y) ⊕ (y ⊕ y)) × (many 4 4 ≡ y ⊕ ((y ⊕ y) ⊕ (y ⊕ y)))
shapes = refl , refl , refl , refl , refl

-- With 1,024 uses: ten sums, and CA33C makes 1,023. But both have 1,024 uses to visit.
short-to-make : (way-down (many 1023 1023) ≡ 10) × (way-down (uses 1023) ≡ 1023)
short-to-make = refl , refl

long-to-visit : (terms (many 1023 1023) ≡ 1024) × (terms (uses 1023) ≡ 1024)
long-to-visit = refl , refl

------------------------------------------------------------------------
-- 2. Outcomes: q = 0, small charges, one that costs too much, and 103 uses

no-charge : asked 0 7 ≡ outcome ((6 , 0) ∷ (3 , 1) ∷ []) exhausted
no-charge = refl

charged : (asked 1 7 ≡ outcome ((6 , 0) ∷ (2 , 1) ∷ []) exhausted) × (asked 3 7 ≡ outcome ((6 , 0) ∷ (0 , 1) ∷ []) exhausted)
        × (asked 4 7 ≡ outcome ((6 , 0) ∷ []) exhausted) × (asked 100 7 ≡ outcome ((6 , 0) ∷ []) exhausted)
charged = refl , refl , refl , refl

less-fuel : (asked 3 6 ≡ outcome ((6 , 0) ∷ []) cut) × (asked 3 0 ≡ outcome [] cut)
less-fuel = refl , refl

-- Decisions first: x isn't 6, then both draws decided, then two decisions about one question
preset : (after 3 6 ((for-x , true) ∷ []) ≡ outcome ((0 , 1) ∷ []) exhausted) × (after 3 0 ((for-x , false) ∷ (for-y , true) ∷ []) ≡ outcome ((6 , 0) ∷ []) exhausted)
       × (after 3 6 ((for-x , true) ∷ (for-x , false) ∷ []) ≡ outcome ((0 , 1) ∷ []) exhausted)
preset = refl , refl , refl

-- A tiny problem with a charge of a million: the cap comes before the sum.
huge : ask-capped 20 9 6 6 1 1000000 7 ≡ outcome ((6 , 0) ∷ []) exhausted
huge = refl

at-the-cap : (ask-capped 3 9 6 6 1 3 7 ≡ asked 3 7) × (ask-capped 2 9 6 6 1 3 7 ≡ asked 3 7)
at-the-cap = refl , refl

------------------------------------------------------------------------
-- 3. The count of uses is what matters. With one use too few a long piece takes one unit less.

one-too-few : ask-with (sum-of (plus use (plus use (plus use (plus use use))))) 9 6 6 1 7 ≡ outcome ((6 , 0) ∷ (1 , 1) ∷ []) exhausted
one-too-few = refl
