{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21D, the part that runs of a check of a stored number that can stop and go on. The
-- number T may be anything. CA20J's `resume` answers in one go, and works for as long as
-- that takes. Here each call gets an allowance of transitions, and may answer `pending`,
-- with a state to go on from. That isn't `invalid`, which is only said when the search is
-- over before T.
--
-- One call walks at most its allowance, one CA14G transition after the other. The number is
-- compared once and subtracted from once in a call, and not at each transition. So
-- even a very long number costs little. The answers so far stay in the search, newest first,
-- and are put in order once, at the end. No call computes how long the whole search is.
module CA21D.Checking where

open import Kics.Base
open import Kics.Runtime
open import Agda.Builtin.Nat using (_-_; _<_)
open import CA14G.Machine using (module Keep)
open import CA11J.Rounds
open Keep using (Search; search′; state; tick)

private variable
  A : Set

-- Where a check stopped: how many transitions are missing, less one, and the search.
record Paused (A : Set) : Set where
  constructor _left-from_
  field
    less-one : Nat
    held     : Search A

-- The first limit, the tree and the number are indices, so a pause can't be taken for one of
-- another check. CA20J's `Checkpoint` has the same three, and comes with proofs that a
-- program doesn't need.
data Checked {A : Set} (first : Nat) (t : Tree A) (T : Nat) : Set where
  success : List A × Session A → Checked first t T
  invalid : Checked first t T
  pending : Paused A → Checked first t T

over : Search A → Bool
over (search′ _ (state _ [] [])) = true
over (search′ _ (state _ _  _))  = false

-- So many transitions, or nothing if the search is over before.
walk : Nat → Search A → Maybe (Search A)
walk zero    s                                      = just s
walk (suc n) (search′ g (state vs [] []))           = nothing
walk (suc n) s@(search′ g (state vs [] (_ ∷ _)))    = walk n (tick by-one s)
walk (suc n) s@(search′ g (state vs (_ ∷ _) _))     = walk n (tick by-one s)

smaller : Nat → Nat → Nat
smaller a b = pick (a < b)
  where
  pick : Bool → Nat
  pick true  = a
  pick false = b

module _ {first : Nat} {t : Tree A} {T : Nat} where

  -- What to say when so many transitions are missing.
  settle : Nat → Search A → Checked first t T
  settle zero    s = success (paused s)
  settle (suc r) s = by (over s)
    where
    by : Bool → Checked first t T
    by true  = invalid
    by false = pending (r left-from s)

  walked-to : Nat → Maybe (Search A) → Checked first t T
  walked-to r nothing  = invalid
  walked-to r (just s) = settle r s

  -- n of R transitions.
  part : (R n : Nat) → Search A → Checked first t T
  part R n s = walked-to (R - n) (walk n s)

  -- Opaque like CA11J's `more`, so that no client's `with` runs it twice.
  opaque
    continue : Nat → Checked first t T → Checked first t T
    continue w (success r)             = success r
    continue w invalid                 = invalid
    continue w (pending (r left-from s)) = part (suc r) (smaller w (suc r)) s

-- No transition is made here.
start : (first : Nat) (t : Tree A) (T : Nat) → Checked first t T
start first t T = settle T (resumed (by-rounds first t))

-- One call after the other.
in-parts : {first : Nat} {t : Tree A} {T : Nat} → List Nat → Checked first t T → Checked first t T
in-parts []       v = v
in-parts (w ∷ ws) v = in-parts ws (continue w v)
