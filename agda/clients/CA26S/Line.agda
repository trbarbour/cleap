{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26S, what computes. `prepare` looks for the step and for the first solution, with
-- CA25L's tests, and keeps five numbers. After that no list is walked: how many solutions a
-- fuel pays for, and which ones, comes from a few operations on these numbers.
module CA26S.Line where

open import Kics.Base
open import CA13D.Arithmetic using (_-_; _*_; _≤ᵇ_; choose; smaller; quotient; roundup)
open import CA13D.General using (size)
open import CA24G.Price using (price)
open import CA25L.Enumerate using (module Coins)

-- The first solution (x , y), the step k + 1 that x falls by, the gain j + 1 that y rises
-- by, and n + 1, the number of solutions
data Found : Set where
  none  : Found
  found : (x y k j n : Nat) → Found

module _ (e m t b c : Nat) where

  -- Each number is computed once and handed on.
  from-start : (k j x y : Nat) → Found
  from-start k j x y = choose (y ≤ᵇ c) (found x y k j (smaller (quotient x k) (quotient (c - y) j))) none

  started : (k j : Nat) → Maybe Nat → Found
  started k j nothing  = none
  started k j (just x) = from-start k j x (Coins.Target.others e m t b c x)

  with-step : Nat → Found
  with-step k = started k (quotient (suc k * suc e) m - 1) (Coins.Target.look e m t b c k (Coins.Target.top e m t b c))

  prepare : Found
  prepare = with-step (Coins.period e m)

------------------------------------------------------------------------
-- Points by their number

point : (x y k j : Nat) → Nat → Nat × Nat
point x y k j i = x - i * suc k , y + i * suc j

-- The points with the numbers a, a + 1, up to n of them
stretch : (x y k j a n : Nat) → List (Nat × Nat)
stretch x y k j a zero    = []
stretch x y k j a (suc n) = point x y k j a ∷ stretch x y k j (suc a) n

number : Found → Nat
number none              = 0
number (found _ _ _ _ n) = suc n

points : Found → List (Nat × Nat)
points none              = []
points (found x y k j n) = stretch x y k j 0 (suc n)

------------------------------------------------------------------------
-- The points between the first and the last one: both numbers are above 0 there, so the
-- price is linear. The points 1 to n whose price is within the fuel are a stretch: where it
-- begins, and how many they are.

data Which : Set where
  rising falling level : (d : Nat) → Which

slope : (k j : Nat) → Which
slope k j = choose (k ≤ᵇ j) (choose (j ≤ᵇ k) (level 0) (falling (j - suc k))) (rising (k - suc j))

-- Of the points 1 to n those from the number r on
from-number : (n r : Nat) → Nat × Nat
from-number n zero    = 1 , n
from-number n (suc r) = suc r , n - r

-- `need` is b + c + 2 and `have` is the fuel with the first solution's numbers added.
inner : Which → (need have n : Nat) → Nat × Nat
inner (rising d)  need have n = 1 , smaller n (quotient (have - need) d)
inner (falling d) need have n = from-number n (roundup (need - have) d)
inner (level _)   need have n = 1 , choose (need ≤ᵇ have) n 0

one-if : {A : Set} → Bool → A → List A
one-if d a = choose d (a ∷ []) []

-- The affordable solutions in three parts, for all worths: the first point if it passes, a
-- stretch between, given by its first number and its length, and the last point if it passes
record Parts : Set where
  constructor parts
  field
    first  : List (Nat × Nat)
    middle : Nat × Nat
    last   : List (Nat × Nat)
open Parts public

module _ (b c fuel : Nat) where

  passes : Nat × Nat → Bool
  passes v = price b c v ≤ᵇ fuel

  split : (x y k j n : Nat) → Parts
  split x y k j zero    = parts (one-if (passes (point x y k j 0)) (point x y k j 0)) (1 , 0) []
  split x y k j (suc n) = parts (one-if (passes (point x y k j 0)) (point x y k j 0)) (inner (slope k j) (2 + (b + c)) (fuel + (x + y)) n)
    (one-if (passes (point x y k j (suc n))) (point x y k j (suc n)))

  listed : Found → List (Nat × Nat)
  listed none              = []
  listed (found x y k j n) = first s ++ (stretch x y k j (fst (middle s)) (snd (middle s)) ++ last s)
    where
    s = split x y k j n

  counted : Found → Nat
  counted none              = 0
  counted (found x y k j n) = size (first s) + (snd (middle s) + size (last s))
    where
    s = split x y k j n

------------------------------------------------------------------------
-- More fuel: only the new solutions, and where they go. If the price rises, they follow the
-- old ones, and if it falls, they come before them. If it is level, the middle can come
-- between the two ends, so each part has its own.

data Update : Set where
  behind ahead : List (Nat × Nat) → Update
  within-parts : (first middle last : List (Nat × Nat)) → Update

fresh : Bool → Bool → Nat × Nat → List (Nat × Nat)
fresh old new v = choose old [] (one-if new v)

module _ (b c old new : Nat) where

  by-slope : Which → (x y k j n : Nat) → Update
  by-slope (rising _)  x y k j n = behind (stretch x y k j (counted b c old (found x y k j n)) (counted b c new (found x y k j n) - counted b c old (found x y k j n)))
  by-slope (falling _) x y k j n = ahead (stretch x y k j (suc n - counted b c new (found x y k j n)) (counted b c new (found x y k j n) - counted b c old (found x y k j n)))
  by-slope (level _)   x y k j zero    = within-parts (fresh (passes b c old (point x y k j 0)) (passes b c new (point x y k j 0)) (point x y k j 0)) [] []
  by-slope (level _)   x y k j (suc n) = within-parts (fresh (passes b c old (point x y k j 0)) (passes b c new (point x y k j 0)) (point x y k j 0))
    (stretch x y k j (suc (held old)) (held new - held old))
    (fresh (passes b c old (point x y k j (suc n))) (passes b c new (point x y k j (suc n))) (point x y k j (suc n)))
    where
    held : Nat → Nat
    held fuel = choose ((2 + (b + c)) ≤ᵇ (fuel + (x + y))) n 0

  update : Found → Update
  update none              = behind []
  update (found x y k j n) = by-slope (slope k j) x y k j n

-- What the client has, by parts, and what it has after an update
Three : Set
Three = List (Nat × Nat) × (List (Nat × Nat) × List (Nat × Nat))

pieces : (b c fuel : Nat) → Found → Three
pieces b c fuel none              = [] , [] , []
pieces b c fuel (found x y k j n) = first s , stretch x y k j (fst (middle s)) (snd (middle s)) , last s
  where
  s = split b c fuel x y k j n

merge : Update → Three → List (Nat × Nat)
merge (behind vs)            (p , q , r) = (p ++ (q ++ r)) ++ vs
merge (ahead vs)             (p , q , r) = vs ++ (p ++ (q ++ r))
merge (within-parts u v w)   (p , q , r) = (p ++ u) ++ ((q ++ v) ++ (r ++ w))
