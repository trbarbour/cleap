{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34F, what computes, second part: which numbers of the interval of CA33E the inequality lets through.
-- For each two of the four members, the product of their two triples is at most the pair times q. This
-- is only true if q isn't 0, so 0 always passes.
module CA34F.Filter where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _*_)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose)
open import CA30R.Ledger using (lowest ; highest)
open import CA33E.Interval

-- The two triples of each pair, and the pair
tests : Proper → List ((Nat × Nat) × Nat)
tests c = ((wxy , wxz) , wx) ∷ ((wxy , wyz) , wy) ∷ ((wxz , wyz) , wz) ∷ ((wxy , xyz) , xy) ∷ ((wxz , xyz) , xz) ∷ ((wyz , xyz) , yz) ∷ []
  where open Proper c

pass : Nat → List ((Nat × Nat) × Nat) → Bool
pass q []                   = true
pass q (((u , v) , p) ∷ ts) = choose ((u * v) ≤ᵇ (p * q)) (pass q ts) false

allows : Proper → Nat → Bool
allows c zero    = true
allows c (suc q) = pass (suc q) (tests c)

-- n numbers from q on, less those that are refused
kept-from : Proper → Nat → Nat → List Nat
kept-from c q zero    = []
kept-from c q (suc n) = choose (allows c q) (q ∷ kept-from c (suc q) n) (kept-from c (suc q) n)

-- What is left of the interval. This lists it, so it is only for short ones.
candidates : Proper → List Nat
candidates c = kept-from c (lowest k) (suc (highest k) - lowest k)
  where k = four-limits c
