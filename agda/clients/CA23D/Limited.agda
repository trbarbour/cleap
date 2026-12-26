{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23D, the part that runs: a client of the search by rounds that may replay for no
-- more than its credit, however often it begins again. It has a number T, which may come
-- from outside, and takes events:
--
--   work w      goes on with the replay, for at most w transitions
--   page r      the next page, if the replay has come to T
--   move-to h   abandons what it has, and begins again with the store h, also with the same
--
-- The credit belongs to the client and not to the session. So a move keeps it, and what an
-- abandoned replay cost stays paid. A replay is charged with the transitions that it made,
-- as the store's search reports them (CA21A), and not with its allowance. The new
-- transitions of a page aren't replay: they are added to the number.
--
-- Three things that a client could mix up have names of their own. `suspended` can go on
-- now. `out-of-credit` can't go on, and says nothing of the number. `no-such-number` is only
-- said when a replay came to the end of the search before T. CA23D.Within has the proofs.
module CA23D.Limited where

open import Kics.Base
open import Kics.Runtime using (Tree; Status; exhausted; cut)
open import Agda.Builtin.Nat using (_-_)
open import CA11J.Rounds using (Request; _answers-within_)
open import CA11J.RoundsStores using (Keeping; SessionIn; by-rounds-in; state-in)
open import CA21A.Counting using (ReplyIn; reply-in; more-counted-in)
open import CA21D.Checking using (smaller)

private variable
  A S : Set

data Event : Set where
  work    : Nat → Event
  page    : Request → Event
  move-to : Keeping → Event

-- `less-one` is how many transitions are missing, less one.
data Standing (A : Set) : Set where
  replaying : (h : Keeping) (less-one : Nat) → SessionIn h A → Standing A
  ready     : (h : Keeping) → SessionIn h A → Standing A
  refused   : Standing A

data Client (A : Set) : Set where
  client : (number credit : Nat) → Standing A → Client A

data Shown (A : Set) : Set where
  answered       : List A → (number : Nat) → Status → Shown A
  there          : Shown A
  suspended      : (missing : Nat) → Shown A
  out-of-credit  : (missing : Nat) → Shown A
  no-such-number : Shown A

-- What is shown, the transitions charged, and the client afterwards. This isn't a record: Agda
-- would take one apart where it is used, and run the request again for each part.
data Step (A : Set) : Set where
  _costing_then_ : Shown A → Nat → Client A → Step A

verdict : (credit : Nat) → Standing A → Shown A
verdict C       (ready _ _)       = there
verdict zero    (replaying _ r _) = out-of-credit (suc r)
verdict (suc _) (replaying _ r _) = suspended (suc r)
verdict C       refused           = no-such-number

told : (cost : Nat) → Client A → Step A
told n c@(client T C s) = verdict C s costing n then c

-- When R transitions are missing.
missing-from : (h : Keeping) (R : Nat) → SessionIn h A → Standing A
missing-from h zero    x = ready h x
missing-from h (suc r) x = replaying h r x

-- The same after a call, which may have come to the end of the search.
settled : (h : Keeping) (R : Nat) → SessionIn h A → Standing A
settled h zero    x = ready h x
settled {A = A} h (suc r) x = by (state-in h x)
  where
  by : Status → Standing A
  by exhausted = refused
  by cut       = replaying h r x

-- As many answers as transitions, so only the quota or the end can stop it (CA20J).
whole : Nat → Request
whole m = m answers-within m

-- What a call may do: no more than it is allowed, than there is credit, and than is missing.
granted : (w C R : Nat) → Nat
granted w C R = smaller w (smaller C R)

worked : (h : Keeping) (T C R : Nat) → ReplyIn h A → Step A
worked h T C R (reply-in _ x n) = told n (client T (C - n) (settled h (R - n) x))

turned : (h : Keeping) (T C : Nat) → ReplyIn h A → Step A
turned h T C (reply-in vs x n) = answered vs (T + n) (state-in h x) costing 0 then client (T + n) C (ready h x)

-- The tree isn't an argument, but how it is built (CA21B): its root would keep all that was
-- looked at, also after a move.
module _ (build : S → Tree A) (first : Nat) (s : S) where

  -- No transition is made here, so a move is free until the next `work`.
  begun : Keeping → (T C : Nat) → Client A
  begun h T C = client T C (missing-from h T (by-rounds-in h first (build s)))

  step : Event → Client A → Step A
  step (work w)    (client T C (replaying h r x)) = worked h T C (suc r) (more-counted-in h (whole (granted w C (suc r))) x)
  step (page r)    (client T C (ready h x))       = turned h T C (more-counted-in h r x)
  step (move-to h) (client T C (replaying _ _ _)) = told 0 (begun h T C)
  step (move-to h) (client T C (ready _ _))       = told 0 (begun h T C)
  step _           c                              = told 0 c

  -- What is shown for each event with its charge, as soon as it is there.
  show-all  : List Event → Client A → List (Shown A × Nat)
  show-then : List Event → Step A → List (Shown A × Nat)
  show-all []       c = []
  show-all (e ∷ es) c = show-then es (step e c)
  show-then es (o costing n then c) = (o , n) ∷ show-all es c
