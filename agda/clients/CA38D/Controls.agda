{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38D, closed cases with numbers written by hand. As in CA37R's, only the single blocks are known before this client.
module CA38D.Controls where

open import Kics.Base
open import CA13H.Language using (Val ; _is_ ; _≢_)
open import CA13H.Brute using (brute)
open import CA15C.Finite using (size)
open import CA15D.Rows using (map)
open import CA27F.Union using (Block ; block ; tuples)
open import CA29D.Controls using (by-table)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger using (from-to ; fresh ; largest)
open import CA32D.Many using (if-gaining)
open import CA33D.Classes using (all-singles)
open import CA36F.Batch using (by-frequency)
open import CA37E.Chain using (chain)
open import CA37R.Controls public using (Seen ; seen ; Region ; shut-with ; open-with ; seen-of) renaming (after to without-cap ; count to count-without)
open import CA37R.Client using (module Resolve)
open import CA38D.Cap
open import CA38D.Client

private variable
  j n : Nat

module _ (as : Family (Block j) n) where
  open Capped if-gaining by-frequency as (each tuples as)

  after : List Budget → Phase j n
  after gs = turns gs (begin (fresh (each tuples as)) (from-to 0 (all-singles (each tuples as))) [])

  -- CA37R's turns without the cap, and then this step's
  taking-over : (earlier later : List Budget) → Phase j n
  taking-over gs hs = turns hs (without-cap as gs)

count : Family (Block j) n → List Budget → Seen
count as gs = seen-of (after as gs)

-- From a lower limit that is known already: what the largest block shows
module _ (as : Family (Block j) n) where
  from-largest from-largest-without : List Budget → Seen
  from-largest         gs = seen-of (turns gs (begin (fresh ns) (from-to (largest ns) (all-singles ns)) []))
    where ns = each tuples as
          open Capped if-gaining by-frequency as ns
  from-largest-without gs = seen-of (turns gs (begin (fresh ns) (from-to (largest ns) (all-singles ns)) []))
    where ns = each tuples as
          open Resolve if-gaining by-frequency as ns

-- The same budget in each of k turns
many : Nat → Budget → List Budget
many zero    g = []
many (suc k) g = g ∷ many k g

------------------------------------------------------------------------
-- 1. The chain of CA37E: four bits, and the sum leaves 15 to 24 in both. If b is 0 the union has 16 tuples, and if b is 1 it has 15.

-- The cap leaves 15 to 16. It can't tell the two apart.
not-settled : (count (chain false) (budget 100 100 0 ∷ []) ≡ seen (from-to 15 16) nothing 20 5 (just (open-with 15 16 0 ∷ [])))
            × (count (chain true) (budget 100 100 0 ∷ []) ≡ seen (from-to 15 16) nothing 20 5 (just (open-with 15 16 0 ∷ [])))
not-settled = refl , refl

-- All 26 direct solves are still needed, also if the limits are read after each one.
all-needed : (count (chain false) (budget 100 100 1 ∷ many 24 (budget 0 0 1)) ≡ seen (from-to 15 16) nothing 20 5 (just (open-with 15 16 25 ∷ [])))
           × ((count (chain false) (budget 100 100 1 ∷ many 99 (budget 0 0 1)) ≡ seen (from-to 16 16) nothing 20 5 (just (open-with 16 16 26 ∷ [])))
           × ((count (chain true) (budget 100 100 1 ∷ many 24 (budget 0 0 1)) ≡ seen (from-to 15 16) nothing 20 5 (just (open-with 15 16 25 ∷ [])))
           × (count (chain true) (budget 100 100 1 ∷ many 99 (budget 0 0 1)) ≡ seen (from-to 15 15) nothing 20 5 (just (open-with 15 15 26 ∷ [])))))
all-needed = refl , refl , refl , refl

-- A phase that CA37R has left without the cap gets it at the next turn. The region itself keeps the limits with which it was opened.
at-a-later-turn : seen-of (taking-over (chain false) (budget 100 100 0 ∷ []) (budget 0 0 9 ∷ [])) ≡ seen (from-to 15 16) nothing 20 5 (just (open-with 15 24 9 ∷ []))
at-a-later-turn = refl

------------------------------------------------------------------------
-- 2. No bit is shown. The hidden name may be anything, or it has to be true, or there are two that differ. There is one empty row, and each block shows it.

no-bits : Family (Block 0) 3
no-bits = ((tt , block 1 tt []) , block 1 tt (inl tt is true ∷ [])) , block 2 tt (inl tt ≢ inr (inl tt) ∷ [])

-- The upper limit is 1 before anything is paid. Without the cap it is 3. If the lower limit has what the largest block shows, that is the number already.
at-most-one : (count no-bits [] ≡ seen (from-to 0 1) nothing 0 0 nothing)
            × ((count-without no-bits [] ≡ seen (from-to 0 3) nothing 0 0 nothing)
            × ((from-largest no-bits [] ≡ seen (from-to 1 1) nothing 0 0 nothing) × (by-table no-bits ≡ 1)))
at-most-one = refl , refl , refl , refl

------------------------------------------------------------------------
-- 3. Duplicates: two blocks that show each row of two bits, and one that shows two rows

twice-full : Family (Block 2) 3
twice-full = ((tt , block 2 ((tt , inl tt) , inr (inl tt)) []) , block 2 ((tt , inl tt) , inr (inl tt)) []) , block 2 ((tt , inl tt) , inr (inl tt)) (inl tt ≢ inr (inl tt) ∷ [])

-- The cap is the number, and nothing is paid, whatever the budget is. Without it three pairs are solved.
nothing-is-paid : (from-largest twice-full (budget 9 9 9 ∷ []) ≡ seen (from-to 4 4) nothing 0 0 nothing)
                × ((from-largest-without twice-full (budget 9 9 9 ∷ []) ≡ seen (from-to 4 4) nothing 3 0 nothing) × (by-table twice-full ≡ 4))
nothing-is-paid = refl , refl , refl

------------------------------------------------------------------------
-- 4. A huge width with a small upper limit. Three powers are made, the last one is 4, and 2^(10^9) never is.

huge : (below 1000000000 3 ≡ 3) × (powers 1000000000 1 3 ≡ 1 ∷ 2 ∷ 4 ∷ [])
huge = refl , refl

-- At the cap, one below it and one above it, and with an upper limit of 0
at-the-edge : (below 4 16 ≡ 16) × ((below 4 15 ≡ 15) × ((below 4 17 ≡ 16) × ((below 4 0 ≡ 0) × (below 0 5 ≡ 1))))
at-the-edge = refl , refl , refl , refl , refl

------------------------------------------------------------------------
-- 5. Search results aren't rows. A hidden name that may be anything gives two results, and with no visible bit both are the empty row. The cap is 1, so
-- it would be wrong for the number of results. The number of different rows is 1 (`tuples`).

repeated : List (Val 0)
repeated = map (λ _ → tt) (brute 1 [])

results-are-more : (size repeated ≡ 2) × ((below 0 2 ≡ 1) × (tuples (block 1 tt []) ≡ 1))
results-are-more = refl , refl , refl
