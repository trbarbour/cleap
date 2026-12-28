{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30D, closed cases with numbers written by hand, small families, and wrong corrections.
module CA30D.Controls where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _==_)
open import CA13H.Language using (Var ; _is_ ; _≐_)
open import CA18H.Lists using (total)
open import CA27F.Controls using (x ; h ; two-of)
open import CA27F.Union using (Block)
open import CA28P.Controls using (small)
open import CA29D.Controls using (three ; chain ; star ; none ; x-true ; h-true ; unlike ; alike ; by-table)
open import CA29D.Forest using (Family ; Forest ; module Sums) renaming (module Blocks to Pairs)
open import CA30D.Exact using (no-triples)
open import CA30D.Triples
open Pairs
open Blocks

private variable
  j n : Nat

four : {X : Set} → X → X → X → X → Family X 4
four a b c d = three a b c , d

chain₄ : Forest 4
chain₄ = chain , just (inl tt)

-- CA29D's lower limit, the new one with the parts of one forest, the number, and CA29D's upper limit
record Seen : Set where
  constructor seen-as
  field
    pairs-only with-triples union highest : Nat

seen : Forest n → Family (Block j) n → Seen
seen F as = seen-as (at-least as) (corrected (prefixes F) as) (by-table as) (at-most F as)

------------------------------------------------------------------------
-- 1. By hand

-- One tuple, 11
single : Block 2
single = two-of (x is true ∷ h is true ∷ [])

fewest : (seen {j = 2} tt tt ≡ seen-as 0 0 0 0) × (seen (tt , nothing) (tt , x-true) ≡ seen-as 2 2 2 2)
fewest = refl , refl

-- The case where neither of CA29D's limits was the number: now the lower one is.
improved : seen chain₄ (four x-true h-true x-true h-true) ≡ seen-as 0 3 3 5
improved = refl

-- The same image four times: both limits are the number.
identical : (seen chain₄ (four single single single single) ≡ seen-as 0 1 1 1) × (seen chain₄ (four x-true x-true x-true x-true) ≡ seen-as 0 2 2 2)
identical = refl , refl

-- The tuple is in the first, third and fourth block, and the chain goes through the second, which
-- is empty. So it isn't linked when the fourth comes. With the empty block last, it is.
order-matters : (seen chain₄ (four single none single single) ≡ seen-as 0 0 1 2) × (seen chain₄ (four single single single none) ≡ seen-as 0 1 1 1)
order-matters = refl , refl

-- The fourth block takes a forest of its own, with the third block below the first: no block has to move.
own-forest : corrected (prefixes chain , star) (four single none single single) ≡ 1
own-forest = refl

-- Triples may be left out: none, one of the three, two of them, all three
left-out : (corrected (no-triples 4) (four x-true x-true x-true x-true) ≡ 0)
         × (corrected (prefixes chain , ((tt , nothing) , nothing) , nothing) (four single single single single) ≡ 0)
         × (corrected (prefixes chain , ((tt , nothing) , just (inl tt)) , nothing) (four single single single single) ≡ 0)
         × (corrected (prefixes chain , chain) (four single single single single) ≡ 1)
left-out = refl , refl , refl , refl

------------------------------------------------------------------------
-- 2. All 2,197 triples of CA28P's thirteen blocks: with an edge between the first two, always the number

differ : Family (Block j) 3 → Nat
differ as with corrected (prefixes chain) as == exactly as
... | true  = 0
... | false = 1

all-small : total (λ a → total (λ b → total (λ c → differ (three a b c)) small) small) small ≡ 0
all-small = refl

------------------------------------------------------------------------
-- 3. Wrong on purpose: every triple is added. The pairs of the earlier blocks then close cycles.

every-triple : Family (Block j) n → Nat
every-triple {n = zero}  _        = 0
every-triple {n = suc n} (as , a) = every-triple as + pairs (met-with as a)

with-every : Family (Block j) n → Nat
with-every as = (singles as + every-triple as) - pairs as

-- Four times one tuple: 4 + 4 - 6 = 2, and the union has 1.
every-fails : (with-every (four single single single single) ≡ 2) × (by-table (four single single single single) ≡ 1)
every-fails = refl , refl

-- Three blocks have one triple only, and four blocks may have tuples in no more than three.
every-neighbour : (with-every (three single single single) ≡ 1) × (with-every (four single single single none) ≡ 1)
every-neighbour = refl , refl
