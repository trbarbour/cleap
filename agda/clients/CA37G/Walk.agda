{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37G, the part that runs, for any members with a number each and a way to solve what two of them have in common.
--
-- The union is taken apart. The first member brings what it shows less what the others show of it, and then come the others alone. What the others show
-- of it is a union again, of what each of them has in common with the first one. So one number is added after the other, and the subtraction is always
-- from the number of the member itself.
--   A member that has nothing in common with the first one doesn't go into the inner union, and so no choice with these two is ever solved. If one of
-- them has the whole first member in it, the first one brings nothing, and the inner union isn't needed.
--   The work can stop after any solve. What is left is a value, and a later budget goes on from there.
module CA37G.Walk where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose ; smaller)
open import CA30R.Ledger using (larger)

module Walk {X : Set} (meet : X → X → Maybe (X × Nat)) where

  -- A member and how many tuples it shows
  Member : Set
  Member = X × Nat

  -- What is left to do for one union, if something has to be solved. `sum` is what earlier members brought.
  data Open : Set where
    -- `a` is the first member. It has to be solved with m and the others behind m. `d`: what was found so far.
    meeting : (sum : Nat) (a m : Member) (ms d rest : List Member) → Open
    -- All have been solved with `a`, and the inner union isn't known yet.
    within  : (sum : Nat) (a : Member) (inner : Open) (rest : List Member) → Open

  data Work : Set where
    done  : Nat → Work
    still : Open → Work

  -- The union of these, after `sum`. One member alone needs no solve.
  next : Nat → List Member → Work
  next s []           = done s
  next s (a ∷ [])     = done (s + snd a)
  next s (a ∷ m ∷ ms) = still (meeting s a m ms [] (m ∷ ms))

  wrap : Nat → Member → Work → List Member → Work
  wrap s a (done k)  rest = next (s + (snd a - k)) rest
  wrap s a (still W) rest = still (within s a W rest)

  onward : Nat → Member → (ms d rest : List Member) → Work
  onward s a []       d rest = wrap s a (next 0 d) rest
  onward s a (m ∷ ms) d rest = still (meeting s a m ms d rest)

  -- One solve: 1 if the two have nothing in common, and what is left
  data Solved-one : Set where
    solved-one : (empty : Nat) → Work → Solved-one

  after-meet : Nat → Member → (ms d rest : List Member) → Maybe Member → Solved-one
  after-meet s a ms d rest nothing  = solved-one 1 (onward s a ms d rest)
  after-meet s a ms d rest (just c) = solved-one 0 (choose (snd a ≤ᵇ snd c) (next s rest) (onward s a ms (c ∷ d) rest))

  step : Open → Solved-one
  step (meeting s a m ms d rest) = after-meet s a ms d rest (meet (fst a) (fst m))
  step (within s a W rest)       = around (step W)
    where
    around : Solved-one → Solved-one
    around (solved-one e W) = solved-one e (wrap s a W rest)

  ------------------------------------------------------------------------
  -- Limits at any time

  most total : List Member → Nat
  most []        = 0
  most (m ∷ ms)  = larger (snd m) (most ms)
  total []       = 0
  total (m ∷ ms) = snd m + total ms

  low-of high-of : Open → Nat
  low-of  (meeting s a m ms d rest) = s + larger (snd a) (most rest)
  low-of  (within s a W rest)       = s + larger (larger (snd a) (most rest)) ((snd a - high-of W) + most rest)
  high-of (meeting s a m ms d rest) = s + ((snd a - most d) + total rest)
  high-of (within s a W rest)       = s + ((snd a - low-of W) + total rest)

  lowest highest : Work → Nat
  lowest  (done s)  = s
  lowest  (still W) = low-of W
  highest (done s)  = s
  highest (still W) = high-of W

  ------------------------------------------------------------------------
  -- Budgets

  record State : Set where
    constructor state
    field
      work     : Work
      low high : Nat        -- the best limits seen so far
      paid     : Nat        -- solves of two members
      empty    : Nat        -- those among them that found nothing in common
  open State public

  -- The limits of the work are read, and the better ones are kept.
  look : Work → (low high paid empty : Nat) → State
  look W l h p e = state W (larger l (lowest W)) (smaller h (highest W)) p e

  -- What a budget does to the work, and then a look
  go : Nat → Work → (low high paid empty : Nat) → State
  go zero    W         l h p e = look W l h p e
  go (suc g) (done s)  l h p e = look (done s) l h p e
  go (suc g) (still W) l h p e = on (step W)
    where
    on : Solved-one → State
    on (solved-one x V) = go g V l h (suc p) (x + e)

  -- One more turn. If the limits meet, nothing is solved.
  turn : Nat → State → State
  turn g S = choose (high S ≤ᵇ low S) S (go g (work S) (low S) (high S) (paid S) (empty S))

  -- From limits that are known already
  begin : (low high : Nat) → List Member → State
  begin l h ms = look (next 0 ms) l h 0 0

  -- The solves that these members can need at most: one for each choice of two or more of them
  choices : Nat → Nat
  choices zero    = 0
  choices (suc k) = k + (choices k + choices k)
