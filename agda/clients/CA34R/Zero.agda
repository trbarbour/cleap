{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34R, what computes: the test of CA34E that could rule out 0. If four blocks share nothing, then each
-- member has as many tuples of its own as a triple in it that isn't empty, if the other two triples in it
-- aren't empty either (CA34E.Right.block-alone). So numbers that break one of these twelve inequalities
-- would leave no room for 0. CA34R.Right proves that they never do when 0 is still possible.
module CA34R.Zero where

open import Kics.Base
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose)
open import CA33E.Interval
open import CA34F.Filter using (candidates)

-- For a member: its three pairs, its three triples, and one more time each triple
room-tests : Nat → Nat × (Nat × Nat) → Nat × (Nat × Nat) → List (Nat × Nat)
room-tests s (p , q , r) (t , u , v) = (pairs + t , all) ∷ (pairs + u , all) ∷ (pairs + v , all) ∷ []
  where
  pairs = p + (q + r)
  all   = s + (t + (u + v))

zero-tests : Proper → List (Nat × Nat)
zero-tests c = room-tests w (wx , wy , wz) (wxy , wxz , wyz) ++ (room-tests x (wx , xy , xz) (wxy , wxz , xyz)
            ++ (room-tests y (wy , xy , yz) (wxy , wyz , xyz) ++ room-tests z (wz , xz , yz) (wxz , wyz , xyz)))
  where open Proper c

all-fit : List (Nat × Nat) → Bool
all-fit []             = true
all-fit ((k , l) ∷ ps) = choose (k ≤ᵇ l) (all-fit ps) false

-- If a triple is empty, the twelve say nothing.
no-empty : Proper → Bool
no-empty c = all-fit ((1 , wxy) ∷ (1 , wxz) ∷ (1 , wyz) ∷ (1 , xyz) ∷ [])
  where open Proper c

zero-open? : Proper → Bool
zero-open? c = choose (no-empty c) (all-fit (zero-tests c)) true

-- CA34F's candidates, less 0 if a test rules it out: what both studies together leave of the interval
without-zero : List Nat → List Nat
without-zero (zero ∷ qs) = qs
without-zero qs          = qs

left-over : Proper → List Nat
left-over c = choose (zero-open? c) (candidates c) (without-zero (candidates c))
