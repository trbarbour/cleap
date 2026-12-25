{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA14F, the selection itself. The rank counts the solutions of x + 2 y = t by increasing y,
-- from 0, before any budget. The payment at a rank and its charge are calculated. Nothing is listed.
module CA14F.Rank where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (_≤_)
open import CA12D.Numbers
open import CA12D.Interval using (Payment; lowest; highest)
open import CA12D.Replay using (charge)

-- A comparison by the machine's test, with its evidence.
compare : (m n : Nat) → (m ≤ n) ⊎ (suc n ≤ m)
compare m n = by (leq m n) refl
  where
  by : (d : Bool) → leq m n ≡ d → (m ≤ n) ⊎ (suc n ≤ m)
  by true  e = inl (leq→≤ m n (subst Holds (sym e) tt))
  by false e = inr (above (or-less m n))
    where
    differ : true ≡ false → ⊥
    differ ()
    above : (m ≤ n) ⊎ (suc n ≤ m) → suc n ≤ m
    above (inl p) = ⊥-elim (differ (trans (sym (leq-yes m n p)) e))
    above (inr q) = q

-- How many solutions there are, and the one at a rank.
size : (t b c : Nat) → Nat
size t b c = suc (highest t c) - lowest t b

payment : (t b rank : Nat) → Payment
payment t b rank = t - twice (lowest t b + rank) , lowest t b + rank

-- The charge of the payment at a rank is what its two draws spend, with t added (`Occurrences.spent`).
charged : (t b c rank : Nat) → Nat
charged t b c rank = charge b c (payment t b rank)

-- Three results, each with its own evidence.
data Selected (t b c fuel rank : Nat) : Set where
  beyond : size t b c ≤ rank → Selected t b c fuel rank                                              -- no such rank, at any budget
  dear   : suc rank ≤ size t b c → suc (t + fuel) ≤ charged t b c rank → Selected t b c fuel rank    -- it is there, and costs more
  chosen : suc rank ≤ size t b c → charged t b c rank ≤ t + fuel → Selected t b c fuel rank

select : (t b c fuel rank : Nat) → Selected t b c fuel rank
select t b c fuel rank = in-range (compare (size t b c) rank)
  where
  in-budget : suc rank ≤ size t b c → (charged t b c rank ≤ t + fuel) ⊎ (suc (t + fuel) ≤ charged t b c rank) → Selected t b c fuel rank
  in-budget p (inl q) = chosen p q
  in-budget p (inr q) = dear p q
  in-range : (size t b c ≤ rank) ⊎ (suc rank ≤ size t b c) → Selected t b c fuel rank
  in-range (inl p) = beyond p
  in-range (inr p) = in-budget p (compare (charged t b c rank) (t + fuel))

-- The three exclude each other, so the evidence settles which one it is.
beyond-or-there : (t b c rank : Nat) → size t b c ≤ rank → suc rank ≤ size t b c → ⊥
beyond-or-there t b c rank p q = absurd (size t b c) rank p q
  where
  absurd : (m n : Nat) → m ≤ n → suc n ≤ m → ⊥
  absurd (suc m) (suc n) p q = absurd m n p q
