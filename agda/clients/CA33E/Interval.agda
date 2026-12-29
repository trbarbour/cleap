{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33E, what computes, first part: what the numbers of four members, of their pairs and of
-- their triples say about the number of all four together. Call that q. Each tuple shows a set of
-- members, and for each such set the number of tuples that show just this set can't be negative:
--
--   for a triple:   its number - q
--   for a pair:     q - (its two triples - its own number)
--   for a member:   (its own number + its three triples) - (its three pairs + q)
--
-- So each triple and each member gives an upper limit for q, and each pair a lower one. The term
-- for a pair is often below zero. Then it says nothing, and `-` on numbers gives the 0 that is right.
-- The additions come first, so nothing else can fall below zero for numbers of a real family.

module CA33E.Interval where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import CA13D.Arithmetic using (smaller)
open import CA30R.Ledger using (Limits ; from-to ; lowest ; highest ; larger)

-- All but the number of all four, with the members w x y z
record Proper : Set where
  constructor proper
  field
    w x y z           : Nat
    wx wy wz xy xz yz : Nat
    wxy wxz wyz xyz   : Nat

-- Of q together with the second number one side is known: the first number.
Side : Set
Side = Nat × Nat

largest-of : List Side → Nat
largest-of []             = 0
largest-of ((s , p) ∷ ss) = larger (s - p) (largest-of ss)

smallest-of : Side → List Side → Nat
smallest-of (s , p) []       = s - p
smallest-of (s , p) (r ∷ rs) = smaller (s - p) (smallest-of r rs)

module _ (c : Proper) where
  open Proper c

  -- Pairs: the two triples are at most the pair and q.
  at-least : List Side
  at-least = (wxy + wxz , wx) ∷ (wxy + wyz , wy) ∷ (wxz + wyz , wz) ∷ (wxy + xyz , xy) ∷ (wxz + xyz , xz) ∷ (wyz + xyz , yz) ∷ []

  -- Triples, and members: the three pairs and q are at most the member and its three triples.
  at-most : List Side
  at-most = (wxz , 0) ∷ (wyz , 0) ∷ (xyz , 0)
          ∷ (w + (wxy + (wxz + wyz)) , wx + (wy + wz)) ∷ (x + (wxy + (wxz + xyz)) , wx + (xy + xz))
          ∷ (y + (wxy + (wyz + xyz)) , wy + (xy + yz)) ∷ (z + (wxz + (wyz + xyz)) , wz + (xz + yz)) ∷ []

  -- For the number of all four
  four-limits : Limits
  four-limits = from-to (largest-of at-least) (smallest-of (wxy , 0) at-most)

  -- For the union: union + (pairs + q) = singles + triples
  all-pairs without-four : Nat
  all-pairs    = wx + (wy + (wz + (xy + (xz + yz))))
  without-four = (w + (x + (y + z))) + (wxy + (wxz + (wyz + xyz)))

  union-with : Nat → Nat
  union-with q = without-four - (all-pairs + q)

  union-limits : Limits
  union-limits = from-to (union-with (highest four-limits)) (union-with (lowest four-limits))
