{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24F, what runs: a page of CA23M's payments, computed at its place. The first paid
-- payment is found as CA23M finds it. The one i places further has i twos less and 2 i ones
-- more, so the i payments before it aren't visited.
module CA24F.Jump where

open import Kics.Base
open import CA13D.Arithmetic using (_-_; _*_; _≤ᵇ_; choose; smaller; quotient)
open import CA19H.Rule using (rule)
open import CA23M.Direct
open import CA23M.Client using (take; Reply; reply)

-- The first payment that the fuel pays for: its twos and its ones
Start : Set
Start = Maybe (Nat × Nat)

search-start : (b c m y x : Nat) → Start
try-start    : (b c m : Nat) → Bool → (y x : Nat) → Start
search-start b c m y x = try-start b c m (paid-for b c m y x) y x
try-start b c m true  y       x = just (y , x)
try-start b c m false zero    x = nothing
try-start b c m false (suc y) x = search-start b c m y (suc (suc x))

start : (t b c m : Nat) → Start
start zero    b c m = nothing
start (suc r) b c m = by (most r b c m)
  where
  by : Nat → Start
  by y = search-start b c m y (r - y * 2)

-- `n` payments from the one that is i places behind y twos and x ones
jump-from : (b n i y x : Nat) → List (Nat × Nat)
jump-from b n i y x = choose (i ≤ᵇ y) (take n (going b (y - i) (x + i * 2))) []

from-start : (b i n : Nat) → Start → List (Nat × Nat)
from-start b i n nothing        = []
from-start b i n (just (y , x)) = jump-from b n i y x

jumped : (i n t b c m : Nat) → Reply
jumped i n t b c m = reply (from-start b i n (start t b c m)) (rule b c m)

------------------------------------------------------------------------
-- How many there are, and the k-th one, without a list

-- One for each two that can be given up, and no more than the ones allow
count-from : (b y x : Nat) → Nat
count-from b y x = choose (x ≤ᵇ b) (smaller (suc y) (suc (quotient (b - x) 1))) 0

at-start : {A : Set} → Start → A → (Nat → Nat → A) → A
at-start nothing        a f = a
at-start (just (y , x)) a f = f y x

how-many : (t b c m : Nat) → Nat
how-many t b c m = at-start (start t b c m) 0 (count-from b)

pair-from : (b k y x : Nat) → Maybe (Nat × Nat)
pair-from b k y x = choose (suc k ≤ᵇ count-from b y x) (just (x + k * 2 , y - k)) nothing

pair-at : (k t b c m : Nat) → Maybe (Nat × Nat)
pair-at k t b c m = at-start (start t b c m) nothing (pair-from b k)
