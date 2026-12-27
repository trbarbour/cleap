{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28L, what computes: the least fuel that pays for at least k solutions of
-- x (e + 1) + y (m + 1) = t. The line is CA26S's five numbers, and no solution is walked. The
-- price of one solution comes from its number on the line, so all that is left is to know
-- which solution is the k-th cheapest.
module CA28L.Least where

open import Kics.Base
open import CA13D.Arithmetic using (_-_; _≤ᵇ_; choose; smaller)
open import CA24G.Price using (price)
open import CA26S.Line using (Found; none; found; point; number)

larger : Nat → Nat → Nat
larger m n = choose (m ≤ᵇ n) n m

-- The k-th cheapest of the numbers p 0 to p n, for k = i + 1, in the three orders that a line
-- can have. For equal worths the two ends cost the least, and all between them cost the same.
in-order from-end by-ends : (p : Nat → Nat) (n i : Nat) → Nat
in-order p n i             = p i
from-end p n i             = p (n - i)
by-ends  p n zero          = smaller (p 0) (p n)
by-ends  p n (suc zero)    = larger (p 0) (p n)
by-ends  p n (suc (suc i)) = p 1

module _ (e m b c : Nat) where

  cost : (x y k j : Nat) → Nat → Nat
  cost x y k j i = price b c (point x y k j i)

  cheapest : (p : Nat → Nat) (n i : Nat) → Nat
  cheapest p n i = choose (suc e ≤ᵇ m) (in-order p n i) (choose (suc m ≤ᵇ e) (from-end p n i) (by-ends p n i))

  -- Nothing, if there are fewer than k solutions
  least : Found → (k : Nat) → Maybe Nat
  least line              zero    = just 0
  least none              (suc i) = nothing
  least (found x y k j n) (suc i) = choose (i ≤ᵇ n) (just (cheapest (cost x y k j) n i)) nothing

  -- The fuel at which the last solution comes. The search ends at b + c, which can be later.
  last-one : Found → Maybe Nat
  last-one line = least line (number line)

finish : (b c : Nat) → Nat
finish b c = b + c
