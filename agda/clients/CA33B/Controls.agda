{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33B, closed cases, with results written by hand: a run of 4 from up to 4 short pieces
-- and 2 long ones, which take 4 each. The pairs are (4,0) and (0,1). The questions are "x = 4?",
-- "x = 3?" and so on, then the same for y from 2 down.
module CA33B.Controls where

open import Kics.Base
open import Kics.Runtime
open import CA31A.Stock using (joined-after; ask-joined)
open import CA32B.Dispatch using (for-x; for-y; ask-any-after)
open import CA33B.Draws
open import CA33B.Exact using (x-rest; y-rest)

private
  under : Supply → ID
  under s = left (right s)

  x4 x3 x2 x1 y2 y1 : ID
  x4 = for-x
  x3 = under x4
  x2 = under x3
  x1 = under x2
  y2 = for-y
  y1 = under y2

  is not : ID → ID × Bool
  is i  = i , false
  not i = i , true

  asked : (fuel : Nat) → Decisions → Outcome (Nat × Nat)
  asked = joined-after 9 4 4 2

-- Nothing decided: six questions on the longest path.
open-draws : (x-rest [] 4 ≡ ask 4 (ask 3 (ask 2 (ask 1 (fixed 0))))) × (asked 6 [] ≡ outcome ((4 , 0) ∷ (0 , 1) ∷ []) exhausted) × (asked 5 [] ≡ outcome ((4 , 0) ∷ []) cut)
open-draws = refl , refl , refl

-- 1. "Not four" removes the pair (4,0) and one question.
not-four : (x-rest (not x4 ∷ []) 4 ≡ ask 3 (ask 2 (ask 1 (fixed 0)))) × (asked 5 (not x4 ∷ []) ≡ outcome ((0 , 1) ∷ []) exhausted) × (asked 4 (not x4 ∷ []) ≡ outcome [] cut)
not-four = refl , refl , refl

-- 2. After "x is 3" nobody asks whether it is 2 or 1. Decisions about that change nothing.
unreachable : (x-rest (is x3 ∷ []) 4 ≡ ask 4 (fixed 3)) × (x-rest (not x2 ∷ is x1 ∷ is x3 ∷ []) 4 ≡ ask 4 (fixed 3))
            × (asked 3 (is x3 ∷ []) ≡ outcome ((4 , 0) ∷ []) exhausted) × (asked 3 (not x2 ∷ is x1 ∷ is x3 ∷ []) ≡ outcome ((4 , 0) ∷ []) exhausted)
unreachable = refl , refl , refl , refl

-- 3. Two decisions about one question: the first in the list counts.
conflict : (asked 6 (is x4 ∷ not x4 ∷ []) ≡ outcome ((4 , 0) ∷ []) exhausted) × (asked 6 (not x4 ∷ is x4 ∷ []) ≡ outcome ((0 , 1) ∷ []) exhausted)
conflict = refl , refl

-- Twice the same is once, also with others between them.
repeated : asked 5 (not x4 ∷ not x1 ∷ not x4 ∷ []) ≡ asked 5 (not x4 ∷ not x1 ∷ [])
repeated = refl

-- 4. No fuel. With an open question left the search is cut, and it finds nothing before that. Without
-- one it ends. The questions of y count too.
no-fuel : (asked 0 (not x4 ∷ not x3 ∷ []) ≡ outcome [] cut) × (asked 0 (is x4 ∷ []) ≡ outcome [] cut) × (asked 0 (is x4 ∷ not y2 ∷ not y1 ∷ []) ≡ outcome ((4 , 0) ∷ []) exhausted)
        × (asked 0 (not x4 ∷ not x3 ∷ not x2 ∷ not x1 ∷ not y2 ∷ is y1 ∷ []) ≡ outcome ((0 , 1) ∷ []) exhausted)
no-fuel = refl , refl , refl , refl

-- 5. A question that comes late may be answered first. The earlier ones stay open.
out-of-order : (x-rest (not x3 ∷ is x1 ∷ []) 4 ≡ ask 4 (ask 2 (fixed 1))) × (paths (ask 4 (ask 2 (fixed 1))) ≡ (4 , 1) ∷ (2 , 2) ∷ (1 , 2) ∷ [])
             × (asked 4 (not x3 ∷ is x1 ∷ []) ≡ outcome ((4 , 0) ∷ []) exhausted) × (asked 3 (not x3 ∷ is x1 ∷ []) ≡ outcome ((4 , 0) ∷ []) cut)
out-of-order = refl , refl , refl , refl

-- 6. A decision about another place changes nothing.
elsewhere : (x-rest (not [] ∷ []) 4 ≡ x-rest [] 4) × (asked 6 (not [] ∷ []) ≡ ask-joined 9 4 4 2 6)
elsewhere = refl , refl

-- 7. A charge of three that arrives at run time: a run of 6 with one long piece of 6
at-run-time : (ask-any-after 9 6 6 1 3 6 (not for-x ∷ []) ≡ outcome ((0 , 1) ∷ []) exhausted) × (ask-any-after 9 6 6 1 3 5 (not for-x ∷ []) ≡ outcome [] cut)
at-run-time = refl , refl
