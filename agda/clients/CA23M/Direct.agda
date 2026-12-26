{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23M, what runs: the payments of CA18B's query with the fee by arithmetic, at any
-- fuel, in the order of the search. There is no tree, no choice and no solver here.
--
-- A payment is x ones and y twos with (y + (y + 1)) + x = t. So y decides x, and one two less
-- is two ones more. The search asks for the most twos first. `going` starts at some y and
-- goes down until there are too many ones. With little fuel the search loses the payments
-- with the most twos, so the start is lower.
module CA23M.Direct where

open import Kics.Base
open import Kics.Runtime using (Outcome; outcome)
open import CA13D.Arithmetic using (_-_; _*_; _≤ᵇ_; smaller; quotient)
open import CA13D.Draws using (sign)
open import CA19H.Rule using (rule)

-- From y twos and x ones downwards, with at most b ones
going : (b y x : Nat) → List (Nat × Nat)
goes  : (b : Nat) → Bool → (y x : Nat) → List (Nat × Nat)
going b y x = goes b (x ≤ᵇ b) y x
goes b false y       x = []
goes b true  zero    x = (x , 0) ∷ []
goes b true  (suc y) x = (x , suc y) ∷ going b y (suc (suc x))

-- What the search has to pay for a payment is c - y for the twos and b - x for the ones, and
-- one unit more for each number that isn't 0. Written without a difference:
paid-for : (b c m y x : Nat) → Bool
paid-for b c m y x = ((b + c) + (sign x + sign y)) ≤ᵇ (m + (x + y))

-- The first payment that the fuel m pays for, and all behind it
from-paid : (b c m y x : Nat) → List (Nat × Nat)
tries     : (b c m : Nat) → Bool → (y x : Nat) → List (Nat × Nat)
from-paid b c m y x = tries b c m (paid-for b c m y x) y x
tries b c m true  y       x = going b y x
tries b c m false zero    x = []
tries b c m false (suc y) x = from-paid b c m y (suc (suc x))

-- The most twos for r units without the fee: no more than there are, than fit into r, and
-- than the fuel could pay for if both numbers were 0
most : (r b c m : Nat) → Nat
most r b c m = smaller (smaller c (quotient r 1)) ((m + r) - (b + c))

payments : (t b c m : Nat) → List (Nat × Nat)
payments zero    b c m = []
payments (suc r) b c m = by (most r b c m)
  where
  by : Nat → List (Nat × Nat)
  by y = from-paid b c m y (r - y * 2)

direct : (t b c m : Nat) → Outcome (Nat × Nat)
direct t b c m = outcome (payments t b c m) (rule b c m)
