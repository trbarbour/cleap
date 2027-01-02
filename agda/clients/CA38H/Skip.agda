{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38H, the part that runs: CA37G's walk, but before each solve it asks whether it is known that the two members share nothing. If so, the walk goes on
-- as after a solve that found nothing (`drop`), and no solve is made or paid. So a known empty choice takes away all choices that contain it, as a solved one does.
--   There are two credits: one for solves and one for known answers that are used. The second one is there because the number of these isn't bounded by
-- the first. Each of both makes the work that is left smaller.
module CA38H.Skip where

open import Kics.Base
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose)
open import CA37G.Walk

module Skip {X : Set} (meet : X → X → Maybe (X × Nat)) (known : X → X → Bool) where
  open Walk meet

  -- Is the next solve of this work one whose answer is known?
  known-next : Open → Bool
  known-next (meeting s a m ms d rest) = known (fst a) (fst m)
  known-next (within s a W rest)       = known-next W

  -- The work after it, if the two members share nothing
  drop : Open → Work
  drop (meeting s a m ms d rest) = onward s a ms d rest
  drop (within s a W rest)       = wrap s a (drop W) rest

  record Ran : Set where
    constructor ran
    field
      left-work : Work
      solves    : Nat
      empties   : Nat      -- of the solves
      skips     : Nat      -- known answers that were used
  open Ran public

  -- `g` solves and `q` known answers at most. If one credit is used up and would be needed, the walk stops.
  walk : (g q : Nat) → Work → (solves empties skips : Nat) → Ran
  asked : Bool → (g q : Nat) → Open → (solves empties skips : Nat) → Ran
  solved : (g q : Nat) → Solved-one → (solves empties skips : Nat) → Ran

  walk g q (done s)  p e z = ran (done s) p e z
  walk g q (still W) p e z = asked (known-next W) g q W p e z

  asked true  g       zero    W p e z = ran (still W) p e z
  asked true  g       (suc q) W p e z = walk g q (drop W) p e (suc z)
  asked false zero    q       W p e z = ran (still W) p e z
  asked false (suc g) q       W p e z = solved g q (step W) p e z

  solved g q (solved-one x V) p e z = walk g q V (suc p) (x + e) z

  record Skipping : Set where
    constructor skipping
    field
      count   : State
      skipped : Nat
  open Skipping public

  seen : (low high : Nat) → Ran → Skipping
  seen l h (ran W p e z) = skipping (look W l h p e) z

  turn-skipping : (g q : Nat) → Skipping → Skipping
  turn-skipping g q (skipping S z) = choose (high S ≤ᵇ low S) (skipping S z) (seen (low S) (high S) (walk g q (work S) (paid S) (empty S) z))

  turns-skipping : List (Nat × Nat) → Skipping → Skipping
  turns-skipping []             S = S
  turns-skipping ((g , q) ∷ gs) S = turns-skipping gs (turn-skipping g q S)
