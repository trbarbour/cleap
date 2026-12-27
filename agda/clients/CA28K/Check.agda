{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28K, what computes. Someone says: for x + (p + 2) y = t, x up to b and y up to c,
-- this pair is the answer number i under this fuel, counted from 0. The check needs these
-- numbers alone. It makes no list, asks for no other row and keeps nothing.
module CA28K.Check where

open import Kics.Base
open import Kics.Runtime using (Status; cut; exhausted)
open import CA13D.Arithmetic using (_-_; _*_; _≤ᵇ_)
open import CA13D.Draws using (ended)
open import CA13D.General using (size)
open import CA13D.Threshold using (lowest)
open import CA24G.Price using (price)

equal : Nat → Nat → Bool
equal m n = (m ≤ᵇ n) && (n ≤ᵇ m)

opposite : Bool → Bool
opposite true  = false
opposite false = true

same-status : Status → Status → Bool
same-status cut       cut       = true
same-status cut       exhausted = false
same-status exhausted cut       = false
same-status exhausted exhausted = true

-- Why a row is refused, in the order of the tests
data Fault : Set where
  wrong-rank   : Fault      -- the answers begin with the fewest coins and take one more each time
  wrong-sum    : Fault
  out-of-range : Fault
  too-dear     : Fault

module _ (p t b c fuel : Nat) where

  -- How many coins the answer number i has
  coins-at : Nat → Nat
  coins-at i = lowest (suc p) t b + i

  pays-target keeps-bounds : Nat × Nat → Bool
  pays-target (x , y)  = equal (x + y * suc (suc p)) t
  keeps-bounds (x , y) = (x ≤ᵇ b) && (y ≤ᵇ c)

  check : (i : Nat) → Nat × Nat → Bool
  check i v = equal (snd v) (coins-at i) && (pays-target v && (keeps-bounds v && (price b c v ≤ᵇ fuel)))

  -- The same tests, with the first one that fails
  fault : (i : Nat) → Nat × Nat → Maybe Fault
  fault i v = first-of (equal (snd v) (coins-at i)) wrong-rank (first-of (pays-target v) wrong-sum
              (first-of (keeps-bounds v) out-of-range (first-of (price b c v ≤ᵇ fuel) too-dear nothing)))
    where
    first-of : Bool → Fault → Maybe Fault → Maybe Fault
    first-of true  f o = o
    first-of false f o = just f

  -- Rows that are said to be the answers from number i on. Each is checked alone.
  checks : (i : Nat) → List (Nat × Nat) → Bool
  checks i []       = true
  checks i (v ∷ vs) = check i v && checks (suc i) vs

  -- The only pair that can be number i, and whether there is none
  candidate : Nat → Nat × Nat
  candidate i = t - coins-at i * suc (suc p) , coins-at i

  none-at : Nat → Bool
  none-at i = opposite (check i (candidate i))

  -- A whole reply: the answers from number i on, all of them, and the status
  check-reply : (i : Nat) → List (Nat × Nat) → Status → Bool
  check-reply i vs s = checks i vs && (none-at (i + size vs) && same-status s (ended ((b + c) ≤ᵇ fuel)))
