{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22M, the part that runs: a client of the search by rounds that can always begin
-- again from one number, with either store. It is CA21A's counted request, CA21B's sum of
-- the transitions and CA21D's check in bounded calls, in one machine that takes events. No
-- proof is here; CA22M.Exact has them.
--
--   allow w     one call of the check, with at most w transitions
--   page r      the next page, if the check has reached the number
--   move-to h   puts the search away, and begins again from the number with the store h
--
-- The number may come from outside. `missing` isn't `no-such-number`, which is only said
-- when the search is over before the number. The number itself may be the end: then
-- the check succeeds, and the next page is empty and says `exhausted`.
module CA22M.Client where

open import Kics.Base
open import Kics.Runtime using (Tree; Status; exhausted; cut)
open import Agda.Builtin.Nat using (_-_)
open import CA11J.Rounds using (Request; _answers-within_)
open import CA11J.RoundsStores using (Keeping; list; compressed; SessionIn; by-rounds-in; state-in)
open import CA21A.Counting using (ReplyIn; reply-in; more-counted-in)
open import CA21D.Checking using (smaller)

private variable
  A S : Set

data Event : Set where
  allow   : Nat → Event
  page    : Request → Event
  move-to : Keeping → Event

-- The number is that of the whole search so far, on whatever store, and not that of this
-- session. In `checking` there is also how many of its transitions are missing, less one.
data Client (A : Set) : Set where
  checking : (h : Keeping) (number less-one : Nat) → SessionIn h A → Client A
  ready    : (h : Keeping) (number : Nat) → SessionIn h A → Client A
  refused  : Client A

data Shown (A : Set) : Set where
  answered       : List A → (number : Nat) → Status → Shown A
  there          : Shown A
  missing        : Nat → Shown A
  no-such-number : Shown A

-- Not a record. Agda would take one apart where it is used, and run the request again for
-- each part.
data Step (A : Set) : Set where
  _then_ : Shown A → Client A → Step A

number-of : Client A → Maybe Nat
number-of (checking _ T _ _) = just T
number-of (ready _ T _)      = just T
number-of refused            = nothing

verdict : Client A → Shown A
verdict (checking _ _ r _) = missing (suc r)
verdict (ready _ _ _)      = there
verdict refused            = no-such-number

-- When so many transitions are missing.
client : (h : Keeping) (T R : Nat) → SessionIn h A → Client A
client h T zero    x = ready h T x
client h T (suc r) x = checking h T r x

-- The same after a call, which may have come to the end of the search.
settled : (h : Keeping) (T R : Nat) → SessionIn h A → Client A
settled h T zero    x = ready h T x
settled {A = A} h T (suc r) x = by (state-in h x)
  where
  by : Status → Client A
  by exhausted = refused
  by cut       = checking h T r x

-- As many answers as transitions, so only the quota or the end can stop it (CA20J).
whole : Nat → Request
whole m = m answers-within m

called : (h : Keeping) (T R : Nat) → ReplyIn h A → Client A
called h T R (reply-in _ x n) = settled h T (R - n) x

turned : (h : Keeping) (T : Nat) → ReplyIn h A → Step A
turned h T (reply-in vs x n) = answered vs (T + n) (state-in h x) then ready h (T + n) x

seen : Client A → Step A
seen c = verdict c then c

-- The tree isn't an argument, but how it is built (CA21B): its root would keep all that
-- was looked at, also after a move.
module _ (build : S → Tree A) (first : Nat) (s : S) where

  -- No transition is made here.
  from-number : Keeping → Nat → Client A
  from-number h T = client h T T (by-rounds-in h first (build s))

  step : Event → Client A → Step A
  step (allow w)   (checking h T r x) = seen (called h T (suc r) (more-counted-in h (whole (smaller w (suc r))) x))
  step (page r)    (ready h T x)      = turned h T (more-counted-in h r x)
  step (move-to h) (checking _ T _ _) = seen (from-number h T)
  step (move-to h) (ready _ T _)      = seen (from-number h T)
  step _           c                  = seen c

  -- What is shown for each event, as soon as it is there.
  show-all      : List Event → Client A → List (Shown A)
  show-then : List Event → Step A → List (Shown A)
  show-all []       c = []
  show-all (e ∷ es) c = show-then es (step e c)
  show-then es (o then c) = o ∷ show-all es c
