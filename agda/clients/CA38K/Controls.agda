{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38K, closed cases with numbers written by hand: the limits of each policy with a credit, and what it spent.
module CA38K.Controls where

open import Kics.Base
open import CA13H.Language using (Var ; Atom ; _is_ ; _≐_ ; _≢_)
open import CA21J.Tuples using (Selection)
open import CA27F.Union using (Block ; block ; tuples)
open import CA29D.Controls using (by-table)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger using (Limits ; from-to)
open import CA32D.Many using (if-gaining)
open import CA32E.Apart using (by-position)
open import CA32E.Ready using (module Zeros ; all-pairs)
open import CA35R.Controls using (in-a-ring)
open import CA36F.Batch using (by-frequency)
open import CA38K.First

private variable
  j n : Nat

module _ {j n : Nat} (as : Family (Block j) n) where
  open Run if-gaining by-frequency as (each tuples as) (Zeros.proved by-position as (all-pairs n)) nothing

  option : Policy
  option = chosen

  with-credit : Policy → Nat → Limits × Nat
  with-credit p a = by (run p a)
    where
    by : Outcome j n → Limits × Nat
    by o = limits-at o , spent o

------------------------------------------------------------------------
-- 1. Four blocks in a ring: x is 0, x = y, y = z, z is 0. All four share 000, so no choice of members is empty, and 2⁴ - 4 - 1 = 11 are to be
-- solved. They have 7 tuples.

ring-has : by-table in-a-ring ≡ 7
ring-has = refl

-- All blocks may hang together, so the option begins at once. It needs all eleven.
at-once : (option in-a-ring ≡ straight) × ((with-credit in-a-ring straight 11 ≡ (from-to 7 7 , 11)) × (with-credit in-a-ring straight 10 ≡ (from-to 5 9 , 10)))
at-once = refl , refl , refl

-- Three pairs that the client pays first are paid again by direct counting. So eleven aren't enough, but the limits are narrower at five.
paid-twice : (with-credit in-a-ring (after 3) 11 ≡ (from-to 6 10 , 11)) × ((with-credit in-a-ring (after 3) 100 ≡ (from-to 7 7 , 14))
           × ((with-credit in-a-ring (after 3) 5 ≡ (from-to 6 10 , 5)) × (with-credit in-a-ring straight 5 ≡ (from-to 4 14 , 5))))
paid-twice = refl , refl , refl , refl

-- The ordinary client stops after all pairs and triples. CA37R's client pays the one four, and so it needs eleven too.
with-the-sum : (with-credit in-a-ring ordinary 100 ≡ (from-to 7 8 , 10)) × ((with-credit in-a-ring joined 100 ≡ (from-to 7 7 , 11)) × (with-credit in-a-ring joined 10 ≡ (from-to 7 8 , 10)))
with-the-sum = refl , refl , refl

-- No credit: what the single blocks tell, and nothing is spent.
without : (with-credit in-a-ring straight 0 ≡ (from-to 4 16 , 0)) × ((with-credit in-a-ring ordinary 0 ≡ (from-to 4 16 , 0)) × (with-credit in-a-ring (after 3) 0 ≡ (from-to 4 16 , 0)))
without = refl , refl , refl

------------------------------------------------------------------------
-- 2. Two regions of three blocks. On each side w one of x, y and z is 0. Each side has 7 tuples.

private
  a b c w : Var 4
  a = inr (inr (inr (inl tt)))
  b = inr (inr (inl tt))
  c = inr (inl tt)
  w = inl tt

  four-bits : Selection 4 4
  four-bits = (((tt , a) , b) , c) , w

  says : Bool → Atom 4 → Block 4
  says s other = block 4 four-bits (other ∷ w is s ∷ [])

  hidden : Bool → Atom 4 → Block 4
  hidden s other = block 5 ((((tt , inr a) , inr b) , inr c) , inr w) (lifted other ∷ inr w ≐ inl tt ∷ inl tt is s ∷ [])
    where
    lifted : Atom 4 → Atom 5
    lifted (x is v) = inr x is v
    lifted (x ≐ y)  = inr x ≐ inr y
    lifted (x ≢ y)  = inr x ≢ inr y

  two-sides : (Bool → Atom 4 → Block 4) → Family (Block 4) 6
  two-sides f = (((((tt , f false (a is false)) , f false (b is false)) , f false (c is false)) , f true (a is false)) , f true (b is false)) , f true (c is false)

-- Each block says itself on which side it is, or only about a hidden name that agrees with the side. They show the same tuples.
in-sight behind : Family (Block 4) 6
in-sight = two-sides says
behind   = two-sides hidden

sides-have : (by-table in-sight ≡ 14) × (by-table behind ≡ 14)
sides-have = refl , refl

-- In sight, the option takes each side alone: four solves for each. Counted in one, nine pairs more are solved, and all of them are empty.
each-side : (option in-sight ≡ after 0) × ((with-credit in-sight (option in-sight) 8 ≡ (from-to 14 14 , 8)) × ((with-credit in-sight straight 8 ≡ (from-to 5 19 , 8)) × (with-credit in-sight straight 17 ≡ (from-to 14 14 , 17))))
each-side = refl , refl , refl , refl

-- Behind a hidden name the hints see nothing. The option begins at once, and it needs all seventeen.
not-seen : (option behind ≡ straight) × ((with-credit behind (option behind) 17 ≡ (from-to 14 14 , 17)) × (with-credit behind (option behind) 8 ≡ (from-to 5 19 , 8)))
not-seen = refl , refl , refl
