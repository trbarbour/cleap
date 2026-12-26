{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24H, what runs: the answers of CA23N's query x + y = t by arithmetic. The price of
-- a pair doesn't depend on its place on the line, but one number that is 0 saves one unit.
-- So the fuel pays for no pair, for those with a 0, or for all of them. The middle case is
-- one single fuel.
module CA24H.Even where

open import Kics.Base
open import Kics.Runtime using (Outcome; outcome)
open import CA13D.Arithmetic using (_-_; _≤ᵇ_; choose; smaller)
open import CA19H.Rule using (rule)

data Paid : Set where
  none ends whole : Paid

-- Two questions, whatever the bounds are. The pair of 0 and 0 saves two units.
paid : (t b c m : Nat) → Paid
paid zero    b c m = choose ((b + c) ≤ᵇ m) whole none
paid (suc r) b c m = choose (suc (suc (b + c)) ≤ᵇ (m + suc r)) whole (choose (suc (b + c) ≤ᵇ (m + suc r)) ends none)

------------------------------------------------------------------------
-- The bounded line: x from the smaller of t and b, as long as y is within c

-- n + 1 pairs from (x , y) on
down : (n x y : Nat) → List (Nat × Nat)
down zero    x y = (x , y) ∷ []
down (suc n) x y = (x , y) ∷ down n (x - 1) (suc y)

top : (t b : Nat) → Nat
top t b = smaller t b

-- How many come after the first one
more-pairs : (t b c : Nat) → Nat
more-pairs t b c = smaller (top t b) (c - (t - top t b))

pairs : (t b c : Nat) → List (Nat × Nat)
pairs t b c = choose ((t - top t b) ≤ᵇ c) (down (more-pairs t b c) (top t b) (t - top t b)) []

-- The pairs with a 0, for t above 0
zeros : (t b c : Nat) → List (Nat × Nat)
zeros t b c = choose (t ≤ᵇ b) ((t , 0) ∷ []) [] ++ choose (t ≤ᵇ c) ((0 , t) ∷ []) []

listed : Paid → (t b c : Nat) → List (Nat × Nat)
listed none  t b c = []
listed ends  t b c = zeros t b c
listed whole t b c = pairs t b c

direct : (t b c m : Nat) → Outcome (Nat × Nat)
direct t b c m = outcome (listed (paid t b c m) t b c) (rule b c m)

------------------------------------------------------------------------
-- The first and the last answer, without those between them

first-last : (n x y : Nat) → List (Nat × Nat)
first-last zero    x y = (x , y) ∷ []
first-last (suc n) x y = (x , y) ∷ (x - suc n , suc n + y) ∷ []

outer-of : Paid → (t b c : Nat) → List (Nat × Nat)
outer-of none  t b c = []
outer-of ends  t b c = zeros t b c
outer-of whole t b c = choose ((t - top t b) ≤ᵇ c) (first-last (more-pairs t b c) (top t b) (t - top t b)) []

outer-pairs : (t b c m : Nat) → List (Nat × Nat)
outer-pairs t b c m = outer-of (paid t b c m) t b c

-- What it is meant to be: the first and the last member of any list, once if it is one
last-of : {A : Set} → A → List A → A
last-of v []       = v
last-of v (w ∷ vs) = last-of w vs

outer : {A : Set} → List A → List A
outer []           = []
outer (v ∷ [])     = v ∷ []
outer (v ∷ w ∷ vs) = v ∷ last-of w vs ∷ []
