{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37G, closed cases with numbers written by hand: the limits, the solves of two blocks, and how many of them found nothing. No limits are known
-- before, so the first ones are what the single blocks say. All take well under a second.
module CA37G.Controls where

open import Kics.Base
open import CA13H.Language using (Var ; Atom ; _is_ ; _≐_ ; _≢_)
open import CA27F.Union using (Block ; block)
open import CA29D.Controls using (by-table)
open import CA29D.Forest using (Family)
open import CA35D.Controls using (four-times)
open import CA35E.Controls using (three ; x ; y ; z)
open import CA35R.Controls using (in-a-ring)
open import CA36E.Controls using (five-points ; four-and-one)
open import CA37G.Packed

private variable
  j n : Nat

record Shown : Set where
  constructor shown
  field
    from to found-none solves : Nat

shown-by : State {j} → Shown
shown-by S = shown (low S) (high S) (empty S) (paid S)

count : Family (Block j) n → List Nat → Shown
count as gs = shown-by (turns gs (unknown as))

------------------------------------------------------------------------
-- 1. A ring of four. CA36R needs six pairs, four triples and one four. Here all 11 choices of two or more are solved too, and nothing else is.

ring : (count in-a-ring (11 ∷ []) ≡ shown 7 7 0 11) × (by-table in-a-ring ≡ 7)
ring = refl , refl

-- One solve less, and half of them: the work isn't done, but the limits are safe.
too-small : (count in-a-ring (10 ∷ []) ≡ shown 5 9 0 10) × (count in-a-ring (5 ∷ []) ≡ shown 4 14 0 5)
too-small = refl , refl

-- What is found counts at once. The first block shows all 8, the second one 4 of them, and the third one all: after one solve at most 4 + 4 + 8. In the
-- other family the first block has z = 0, the second one x and y, and the third one x. After two solves the first one shares 1 and 2 tuples with them, so
-- at least 2 and at most 3 with both together. It brings 1 or 2, and the others at least 4 and at most 6.
found-counts : (count (((tt , three []) , three (x is false ∷ [])) , three []) (1 ∷ []) ≡ shown 8 16 0 1)
             × (count (((tt , three (x is false ∷ [])) , three (x is false ∷ y is false ∷ [])) , three (z is false ∷ [])) (2 ∷ []) ≡ shown 5 8 0 2)
found-counts = refl , refl

-- In parts, and with more than is needed
in-parts : (count in-a-ring (3 ∷ 0 ∷ 4 ∷ 4 ∷ []) ≡ shown 7 7 0 11) × (count in-a-ring (99 ∷ 99 ∷ []) ≡ shown 7 7 0 11)
in-parts = refl , refl

-- Without a budget
at-first : count in-a-ring [] ≡ shown 4 16 0 0
at-first = refl

------------------------------------------------------------------------
-- 2. Blocks that are the same. The first solve says that the whole first block is in the second one. So no inner union is taken apart: one solve for each
-- block but the last one, and not 10 pairs, 10 triples and so on.

same-five : (count five-points (99 ∷ []) ≡ shown 1 1 0 4) × (by-table five-points ≡ 1)
same-five = refl , refl

same-four : count four-times (99 ∷ []) ≡ shown 2 2 0 3
same-four = refl

------------------------------------------------------------------------
-- 3. x is 0 twice, y is 0, z is 0, and x is 1. The last block shares nothing with the first two. Two solves say so, and no choice with these is solved.

skipped : count four-and-one (99 ∷ []) ≡ shown 8 8 2 14
skipped = refl

-- A block that shows nothing is left out, wherever it stands.
nothing-in-it : Block 3
nothing-in-it = three (x ≢ x ∷ [])

with-none : (count ((in-a-ring , nothing-in-it)) (99 ∷ []) ≡ shown 7 7 0 11) × (count (tt , nothing-in-it) [] ≡ shown 0 0 0 0)
with-none = refl , refl

-- No block, and one
few : (count {3} {0} tt [] ≡ shown 0 0 0 0) × (count (tt , three (x is false ∷ [])) [] ≡ shown 4 4 0 0)
few = refl , refl

------------------------------------------------------------------------
-- 4. Limits that meet: nothing is paid.

nothing-to-do : shown-by (turns (99 ∷ []) (started 7 7 in-a-ring)) ≡ shown 7 7 0 0
nothing-to-do = refl

private
  x₀ : Var 1
  x₀ = inl tt

  bit : List (Atom 1) → Block 1
  bit = block 1 (tt , x₀)

-- The limits can meet before the work is done. The next turn sees that, and one long turn doesn't.
less-in-turns : (count (((tt , bit (x₀ is true ∷ [])) , bit (x₀ is false ∷ [])) , bit []) (4 ∷ []) ≡ shown 2 2 2 4)
              × (count (((tt , bit (x₀ is true ∷ [])) , bit (x₀ is false ∷ [])) , bit []) (3 ∷ 1 ∷ []) ≡ shown 2 2 1 3)
less-in-turns = refl , refl
