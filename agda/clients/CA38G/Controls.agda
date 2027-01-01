{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38G, closed cases with lists written by hand: which choices of blocks are paid for, in which order, and how many tuples each one shows. In a choice
-- the first bit is the oldest block. All take well under a second.
module CA38G.Controls where

open import Kics.Base
open import CA13H.Language using (Var ; Atom ; _is_ ; _≐_ ; _≢_)
open import CA27F.Union using (Block ; block)
open import CA29D.Forest using (Family)
open import CA36E.Controls using (five-points)
open import CA37G.Controls using (Shown ; shown ; shown-by ; count)
open import CA37G.Packed using (started ; turns)
open import CA38G.OfBlocks using (paid-log)

private
  x₀ : Var 1
  x₀ = inl tt

  bit : List (Atom 1) → Block 1
  bit = block 1 (tt , x₀)

  yes no : Bool
  yes = true
  no  = false

no-condition is-0 is-1 nothing-in-it : Block 1
no-condition  = bit []
is-0          = bit (x₀ is false ∷ [])
is-1          = bit (x₀ is true ∷ [])
nothing-in-it = bit (x₀ ≢ x₀ ∷ [])

------------------------------------------------------------------------
-- 1. The three blocks whose limits meet early: x is 1, x is 0, and no condition. The newest one is solved with each of the others, then the two joint
-- blocks with each other, and then the two old ones. The third solve finds nothing, and then both limits are 2. The fourth one isn't needed.

early : Family (Block 1) 3
early = ((tt , is-1) , is-0) , no-condition

early-log : paid-log early 9 ≡ ((no ∷ yes ∷ yes ∷ []) , 1) ∷ ((yes ∷ no ∷ yes ∷ []) , 1) ∷ ((yes ∷ yes ∷ yes ∷ []) , 0) ∷ ((yes ∷ yes ∷ []) , 0) ∷ []
early-log = refl

-- At once all four are paid for. In two turns the second one sees that the limits meet, and pays nothing.
early-turns : (count early (4 ∷ []) ≡ shown 2 2 2 4) × (count early (3 ∷ 1 ∷ []) ≡ shown 2 2 1 3)
early-turns = refl , refl

-- A stop where the limits don't meet saves nothing.
late-turns : (count early (2 ∷ 2 ∷ []) ≡ shown 2 2 2 4) × (count early (1 ∷ 0 ∷ 1 ∷ 1 ∷ 1 ∷ []) ≡ shown 2 2 1 3)
late-turns = refl , refl

-- Limits that were known before don't make a solve free. They only can make it needless.
known-before : (shown-by (turns (4 ∷ []) (started 2 3 early)) ≡ shown 2 2 2 4) × (shown-by (turns (4 ∷ []) (started 2 2 early)) ≡ shown 2 2 0 0)
known-before = refl , refl

------------------------------------------------------------------------
-- 2. A solve that finds nothing is paid once, and no choice with these two comes later. Here the newest block is apart from the second one. It is the same
-- as the oldest one, so its part ends there.

apart : Family (Block 1) 3
apart = ((tt , is-1) , is-0) , is-1

apart-log : paid-log apart 9 ≡ ((no ∷ yes ∷ yes ∷ []) , 0) ∷ ((yes ∷ no ∷ yes ∷ []) , 1) ∷ ((yes ∷ yes ∷ []) , 0) ∷ []
apart-log = refl

------------------------------------------------------------------------
-- 3. Five blocks that are equal are still five. Each is covered by the next older one.

equal-log : paid-log five-points 99 ≡ ((no ∷ no ∷ no ∷ yes ∷ yes ∷ []) , 1) ∷ ((no ∷ no ∷ yes ∷ yes ∷ []) , 1) ∷ ((no ∷ yes ∷ yes ∷ []) , 1) ∷ ((yes ∷ yes ∷ []) , 1) ∷ []
equal-log = refl

------------------------------------------------------------------------
-- 4. A block that shows nothing is in no choice, and the others keep their places.

with-a-gap : Family (Block 1) 3
with-a-gap = ((tt , is-1) , nothing-in-it) , no-condition

gap-log : paid-log with-a-gap 9 ≡ ((yes ∷ no ∷ yes ∷ []) , 1) ∷ []
gap-log = refl

-- No block, one block, and no budget
few-logs : (paid-log {1} {0} tt 9 ≡ []) × ((paid-log (tt , is-1) 9 ≡ []) × (paid-log early 0 ≡ []))
few-logs = refl , (refl , refl)
