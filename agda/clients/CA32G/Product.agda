{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32G, the part that runs: the mass of a block's tuples without a list of them, if a tuple weighs the
-- product of one weight for each visible position. CA13H's store says which names are free. The tuples
-- are all choices of a bit for each free class that is seen. A class at several positions takes their weights
-- together, turned where the position shows the negation. A hidden class adds no tuple, so it is left out.
module CA32G.Product where

open import Kics.Base
open import Agda.Builtin.Nat using (_*_)
open import CA13H.Language using (Val)
open import CA13H.Store using (Form ; Store ; top ; not ; solve)
open import CA15D.Rows using (Row)
open import CA24K.Classes using (as-row ; older ; mentions)
open import CA24K.Image using (nought)
open import CA27F.Union using (Block ; names ; selected ; says ; joint)
open import CA29D.Forest using (Family ; Forest ; module Sums)
open import CA29F.Weights using (Pair ; chosen ; both ; Table)
open import CA30D.Triples using (prefixes ; module Corrected)

private variable
  j n : Nat

-- The weight of a tuple: at each position the weight of its bit
weigh : (j : Nat) → Table j → Val j → Nat
weigh zero    P       v       = 1
weigh (suc j) (P , p) (v , b) = weigh j P v * chosen p b

------------------------------------------------------------------------
-- 1. The positions that show the newest name

-- The weights that they have together, if the name is `false`, and if it is `true`
at-once : Bool ⊎ Form n → Pair → Pair → Pair
at-once (inl s) p (x , y) = (x * chosen p s) , (y * chosen p (not s))
at-once (inr _) p xy      = xy

seen-pair : (w j : Nat) → Row (suc w) j → Table j → Pair
seen-pair w zero    r       P       = 1 , 1
seen-pair w (suc j) (r , f) (P , p) = at-once (top w f) p (seen-pair w j r P)

-- The table of the other positions. Those that were counted weigh 1 from now on.
if-left : Bool ⊎ Form n → Pair → Pair
if-left (inl _) p = 1 , 1
if-left (inr _) p = p

others : (w j : Nat) → Row (suc w) j → Table j → Table j
others w zero    r       P       = tt
others w (suc j) (r , f) (P , p) = others w j r P , if-left (top w f) p

------------------------------------------------------------------------
-- 2. The mass, name by name

-- No name is left, so each position has its bit.
fixed-bits : (j : Nat) → Row zero j → Table j → Nat
fixed-bits zero    r             P       = 1
fixed-bits (suc j) (r , (b , _)) (P , p) = fixed-bits j r P * chosen p b

product  : (w j : Nat) → Store w → Row w j → Table j → Nat
product′ : Bool → (w j : Nat) → Store w → Row (suc w) j → Table j → Nat
product zero    j σ             r P = fixed-bits j r P
product (suc w) j (σ , just h)  r P = product w j σ (older w j h r) P
product (suc w) j (σ , nothing) r P = product′ (mentions w j r) w j σ r P
product′ true  w j σ r P = product w j σ (older w j nought r) (others w j r P) * both (seen-pair w j r P)
product′ false w j σ r P = product w j σ (older w j nought r) P

-- Contradicting conditions show nothing.
in-store : (b : Block j) → Table j → Maybe (Store (names b)) → Nat
in-store     b P nothing  = 0
in-store {j} b P (just σ) = product (names b) j σ (as-row (names b) j (selected b)) P

product-mass : Table j → Block j → Nat
product-mass P b = in-store b P (solve (names b) (says b))

-- What two blocks show together, by CA27F's block for both
pair-mass : Table j → Block j → Block j → Nat
pair-mass P a b = product-mass P (joint a b)

------------------------------------------------------------------------
-- 3. CA31G's limits for the mass of a union, with these masses. No tuple is listed.

lower-limit upper-limit : Table j → Forest n → Family (Block j) n → Nat
lower-limit P F = Corrected.corrected joint (product-mass P) (prefixes F)
upper-limit P F = Sums.at-most joint (product-mass P) F
