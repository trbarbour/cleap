{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38D, what computes, first part: an upper limit that no union of rows with j visible bits can pass. There are only 2^j different rows, whatever the
-- hidden names are. `below j h` is the smaller one of h and 2^j (`Universe.is-smaller`). The power is made by doubling, and only while it is below h. So with
-- a small h it takes few steps, and no number above 2h is made (`Universe.none-is-large`), however large j is.
module CA38D.Cap where

open import Kics.Base
open import CA13D.Arithmetic using (_≤ᵇ_ ; smaller)
open import CA30R.Ledger using (Limits ; from-to ; lowest ; highest)

-- `p`: the power so far, `k`: how many bits are left
mutual
  doubled : (k p h : Nat) → Nat
  doubled zero    p h = smaller h p
  doubled (suc k) p h = unless-met (h ≤ᵇ p) k p h

  unless-met : Bool → (k p h : Nat) → Nat
  unless-met true  k p h = h
  unless-met false k p h = doubled k (p + p) h

below : (j high : Nat) → Nat
below j h = doubled j 1 h

capped : Nat → Limits → Limits
capped j k = from-to (lowest k) (below j (highest k))

-- Every power that `doubled` makes, the first one first. Nothing that runs uses it.
mutual
  powers : (k p h : Nat) → List Nat
  powers zero    p h = p ∷ []
  powers (suc k) p h = p ∷ powers-unless (h ≤ᵇ p) k p h

  powers-unless : Bool → (k p h : Nat) → List Nat
  powers-unless true  k p h = []
  powers-unless false k p h = powers k (p + p) h
