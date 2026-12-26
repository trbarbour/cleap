{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23B, the part that runs of a check of a stored number that can stop and go on, and
-- keeps no answer. It is CA21D's `continue` with CA22A's `after-transitions` as its walk.
-- What it hands over, when it succeeds, is the session at the stored place. A pause holds
-- a session and a number, and CA11J's sessions have no place for an answer.
--
-- `after-transitions` doesn't say if the search is over too early. So a stretch stops one
-- transition before its last. If the search is over there, the number was too large.
module CA23B.Forgetful where

open import Kics.Base
open import Kics.Runtime
open import Agda.Builtin.Nat using (_-_)
open import CA11J.Rounds
open import CA21D.Checking using (smaller)
open import CA22A.Replay using (after-transitions)

private variable
  A : Set

-- How many transitions are missing, less one, and the search.
record Halted (A : Set) : Set where
  constructor _left-at_
  field
    less-one : Nat
    place    : Session A

-- The indices are those of CA21D's `Checked`.
data Verified {A : Set} (first : Nat) (t : Tree A) (T : Nat) : Set where
  success : Session A → Verified first t T
  invalid : Verified first t T
  pending : Halted A → Verified first t T

last-step : Session A → Maybe (Session A)
last-step x = by (state-of x)
  where
  by : Status → Maybe (Session _)
  by exhausted = nothing
  by cut       = just (after-transitions 1 x)

-- So many transitions, or nothing if the search is over before.
stretch : Nat → Session A → Maybe (Session A)
stretch zero    x = just x
stretch (suc n) x = last-step (after-transitions n x)

module _ {first : Nat} {t : Tree A} {T : Nat} where

  -- What to say when so many transitions are missing.
  settle : Nat → Session A → Verified first t T
  settle zero    x = success x
  settle (suc r) x = by (state-of x)
    where
    by : Status → Verified first t T
    by exhausted = invalid
    by cut       = pending (r left-at x)

  stretched-to : Nat → Maybe (Session A) → Verified first t T
  stretched-to r nothing  = invalid
  stretched-to r (just x) = settle r x

  -- n of R transitions.
  part : (R n : Nat) → Session A → Verified first t T
  part R n x = stretched-to (R - n) (stretch n x)

  -- Opaque like CA11J's `more`, so that no client's `with` runs it twice.
  opaque
    go-on : Nat → Verified first t T → Verified first t T
    go-on w (success x)             = success x
    go-on w invalid                 = invalid
    go-on w (pending (r left-at x)) = part (suc r) (smaller w (suc r)) x

-- No transition is made here.
begin : (first : Nat) (t : Tree A) (T : Nat) → Verified first t T
begin first t T = settle T (by-rounds first t)

-- One call after the other.
in-calls : {first : Nat} {t : Tree A} {T : Nat} → List Nat → Verified first t T → Verified first t T
in-calls []       v = v
in-calls (w ∷ ws) v = in-calls ws (go-on w v)
