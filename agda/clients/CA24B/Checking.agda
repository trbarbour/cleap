{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24B, the part that runs of a check of a stored number that can stop and go on,
-- keeps no answer, and is there for both of CA11J's stores. With the list it is CA23B's
-- check as it stands. With compressed paths it has a walk of its own over CA17D's
-- transitions. No proof is here; CA24B.Exact has them.
--
-- `walkᶜ` says by itself if the search is over too early, so nothing has to be looked at
-- between the calls. It drops each answer when it comes to it. What is held between two
-- calls is a number and a session, and CA11J's sessions have no place for an answer.
module CA24B.Checking where

open import Kics.Base
open import Kics.Runtime using (Tree; Status; exhausted; cut)
open import Agda.Builtin.Nat using (_-_)
open import CA11J.RoundsStores using (Keeping; list; compressed; Sessionᶜ; sessionᶜ; SessionIn; by-rounds-in; state-in)
open import CA21D.Checking using (smaller)
open import CA23B.Forgetful using (stretch)
import CA17D.Machine as C

private variable
  A : Set

------------------------------------------------------------------------
-- So many transitions, or nothing if the search is over before

walkᶜ : Nat → List (C.Item A) → List (C.Waiting A) → Maybe (Sessionᶜ A)
walkᶜ-on : Nat → C.State A → Maybe (Sessionᶜ A)
walkᶜ zero    ps                 ws         = just (sessionᶜ ps ws)
walkᶜ (suc n) []                 []         = nothing
walkᶜ (suc n) []                 ws@(_ ∷ _) = walkᶜ n (C.opened zero ws []) []
walkᶜ (suc n) (C.item k τ t ∷ p) ws         = walkᶜ-on n (C.advance [] ws k τ t p)
walkᶜ-on n (C.state _ ps ws) = walkᶜ n ps ws

stretch-in : (h : Keeping) → Nat → SessionIn h A → Maybe (SessionIn h A)
stretch-in list       n x                = stretch n x
stretch-in compressed n (sessionᶜ ps ws) = walkᶜ n ps ws

------------------------------------------------------------------------
-- The check

-- The store is in the type beside CA21D's indices, so a pause can't go on with the other
-- one. A pause says how many transitions are missing, less one.
data Verified (h : Keeping) {A : Set} (first : Nat) (t : Tree A) (T : Nat) : Set where
  success : SessionIn h A → Verified h first t T
  invalid : Verified h first t T
  pending : (less-one : Nat) → SessionIn h A → Verified h first t T

module _ {h : Keeping} {first : Nat} {t : Tree A} {T : Nat} where

  -- What to say when so many transitions are missing.
  settle : Nat → SessionIn h A → Verified h first t T
  settle zero    x = success x
  settle (suc r) x = by (state-in h x)
    where
    by : Status → Verified h first t T
    by exhausted = invalid
    by cut       = pending r x

  stretched-to : Nat → Maybe (SessionIn h A) → Verified h first t T
  stretched-to r nothing  = invalid
  stretched-to r (just x) = settle r x

  -- n of R transitions.
  part : (R n : Nat) → SessionIn h A → Verified h first t T
  part R n x = stretched-to (R - n) (stretch-in h n x)

  -- One call, with at most w transitions. Opaque like CA11J's `more`, so that no client's
  -- `with` runs it twice.
  opaque
    go-on : Nat → Verified h first t T → Verified h first t T
    go-on w (success x)   = success x
    go-on w invalid       = invalid
    go-on w (pending r x) = part (suc r) (smaller w (suc r)) x

-- No transition is made here.
begin : (h : Keeping) (first : Nat) (t : Tree A) (T : Nat) → Verified h first t T
begin h first t T = settle T (by-rounds-in h first t)

-- One call after the other.
in-calls : {h : Keeping} {first : Nat} {t : Tree A} {T : Nat} → List Nat → Verified h first t T → Verified h first t T
in-calls []       v = v
in-calls (w ∷ ws) v = in-calls ws (go-on w v)
