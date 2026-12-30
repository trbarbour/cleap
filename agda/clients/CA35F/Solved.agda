{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35F, what computes: a block's conditions are solved once, and what they say of its positions is kept. Then another
-- block can be joined with that, and the block's own names and conditions aren't gone through again.
--   After the solve each position shows a fixed bit, or a free bit, or a free bit turned round. Free bits that no position shows are
-- dropped. So the block shows a tuple for each row of the free bits that are left, and different rows show different tuples.
module CA35F.Solved where

open import Kics.Base
open import CA13H.Language using (Var ; _is_ ; _≐_ ; _≢_ ; Atom ; Problem)
open import CA13H.Store using (Form ; Store ; top ; solve)
open import CA15D.Rows using (Row ; map)
open import CA19D.Spec using (rename)
open import CA21J.Tuples using (Selection)
open import CA24K.Classes using (as-row ; older ; mentions)
open import CA24K.Image using (nought)
open import CA27F.Union using (Block ; block ; moved ; tuples ; power-of) renaming (older to of-free ; newer to of-block)

private variable
  j : Nat

record Solved (j : Nat) : Set where
  constructor solved
  field
    free  : Nat
    shows : Row free j       -- at each position a bit, or a free bit, turned round or not
open Solved public

------------------------------------------------------------------------
-- 1. Solved once

-- One more free bit. The positions that depend on it show it, and the others stay.
one-more : {w c : Nat} → Bool ⊎ Form w → Form c → Form (suc c)
one-more (inl p) _            = p , just (inl tt)
one-more (inr _) (p , nothing) = p , nothing
one-more (inr _) (p , just x)  = p , just (inr x)

more-shown : (w c j : Nat) → Row (suc w) j → Row c j → Row (suc c) j
more-shown w c zero    _       _       = tt
more-shown w c (suc j) (r , f) (q , g) = more-shown w c j r q , one-more (top w f) g

if-shown : {w : Nat} → Bool → Row (suc w) j → Solved j → Solved j
if-shown     false r S            = S
if-shown {w = w} true  r (solved c q) = solved (suc c) (more-shown w c _ r q)

-- The names are gone through once, the newest first.
forms : (w j : Nat) → Store w → Row w j → Solved j
forms zero    j σ             r = solved 0 r
forms (suc w) j (σ , just h)  r = forms w j σ (older w j h r)
forms (suc w) j (σ , nothing) r = if-shown (mentions w j r) r (forms w j σ (older w j nought r))

-- `nothing`: the block shows no tuple.
kept : (w j : Nat) → Selection w j → Maybe (Store w) → Maybe (Solved j)
kept w j s nothing  = nothing
kept w j s (just σ) = just (forms w j σ (as-row w j s))

solve-block : Block j → Maybe (Solved j)
solve-block {j} (block w s ds) = kept w j s (solve w ds)

-- The number of its tuples needs no other solve.
number-of : Maybe (Solved j) → Nat
number-of nothing  = 0
number-of (just S) = power-of (free S)

------------------------------------------------------------------------
-- 2. Another block, restricted to it

-- The name x of the block has the bit that the position shows.
link : {c w : Nat} → Form c → Var w → Atom (w + c)
link {c} {w} (p     , nothing) x = of-block c w x is p
link {c} {w} (false , just k)  x = of-block c w x ≐ of-free c w k
link {c} {w} (true  , just k)  x = of-block c w x ≢ of-free c w k

links : (c w j : Nat) → Row c j → Selection w j → Problem (w + c)
links c w zero    _       _       = []
links c w (suc j) (r , f) (s , x) = link f x ∷ links c w j r s

each-name : (c : Nat) → Selection c c
each-name zero    = tt
each-name (suc c) = moved inr c (each-name c) , inl tt

-- Its positions are the free bits. So it shows a row of these for each tuple that both show.
restricted : (S : Solved j) → Block j → Block (free S)
restricted {j} (solved c r) (block w s ds) = block (w + c) (moved (of-free c w) c (each-name c)) (links c w j r s ++ map (rename (of-block c w)) ds)

-- How many tuples both show. If the first one shows none, the second isn't looked at.
with-solved : Maybe (Solved j) → Block j → Nat
with-solved nothing  e = 0
with-solved (just S) e = tuples (restricted S e)
