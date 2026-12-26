{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23A, the part that runs: a client that reads page after page of the search by
-- rounds. After each page it keeps its session, or discards it and keeps one number, the
-- transitions of all pages so far. When the next request arrives, it makes that many
-- transitions again, and then the page. A discard without a next request costs nothing.
--
-- A policy decides, from the number and a state of its own. `by-list` follows a list of
-- decisions, `always` and `never` do what they say, and `geometric` discards only when the
-- number is at least twice that of the discard before.
--
-- Each page says how many transitions were made again for it. They aren't in its number.
-- CA23A.Exact has the proofs.
module CA23A.Paging where

open import Kics.Base
open import Kics.Runtime using (Tree; Status)
open import Agda.Builtin.Nat using (_<_)
open import CA11J.Rounds using (Request; _answers-within_)
open import CA11J.RoundsStores using (Keeping; SessionIn; by-rounds-in; state-in)
open import CA21A.Counting using (ReplyIn; reply-in; more-counted-in)

private variable
  A S : Set

-- The store is the one to go on with. It may be another one (CA21C).
data After : Set where
  keep    : After
  discard : Keeping → After

record Policy : Set₁ where
  constructor policy
  field
    State  : Set
    decide : State → (number : Nat) → After × State
open Policy public

-- When the list is at its end, it keeps.
by-list : Policy
by-list = policy (List After) next
  where
  next : List After → Nat → After × List After
  next []       T = keep , []
  next (a ∷ as) T = a , as

never : Policy
never = policy ⊤ λ _ _ → keep , tt

always : Keeping → Policy
always h = policy ⊤ λ _ _ → discard h , tt

-- The state is the number at the last discard, and 0 at first.
geometric : Keeping → Policy
geometric h = policy Nat λ p T → by p T (T < p + p)
  where
  by : (p T : Nat) → Bool → After × Nat
  by p T true  = keep , p
  by p T false = discard h , T

-- What it has between two pages: the session, or nothing but the store to use.
data Kept (A : Set) : Set where
  held : (h : Keeping) → SessionIn h A → Kept A
  away : Keeping → Kept A

data Page (A : Set) : Set where
  page : List A → (number : Nat) → Status → (again : Nat) → Page A

-- As many answers as transitions, so only the quota or the end can stop it (CA20J).
whole : Nat → Request
whole m = m answers-within m

-- The tree isn't an argument, but how it is built (CA21B): its root would keep all that was
-- looked at, also when the session is discarded.
module _ (build : S → Tree A) (first : Nat) (s : S) where

  fresh : (h : Keeping) → SessionIn h A
  fresh h = by-rounds-in h first (build s)

  module _ (P : Policy) where

    pages   : State P → (T : Nat) → Kept A → List Request → List (Page A)
    rebuilt : {h : Keeping} → State P → (T : Nat) → Request → List Request → ReplyIn h A → List (Page A)
    turned  : {h : Keeping} → State P → (T again : Nat) → List Request → ReplyIn h A → List (Page A)
    given-out : {h : Keeping} → (T again : Nat) → List Request → List A → SessionIn h A → After × State P → List (Page A)

    pages p T k          []       = []
    pages p T (held h x) (r ∷ rs) = turned p T 0 rs (more-counted-in h r x)
    pages p T (away h)   (r ∷ rs) = rebuilt p T r rs (more-counted-in h (whole T) (fresh h))
    rebuilt {h} p T r rs (reply-in _ x m) = turned p T m rs (more-counted-in h r x)
    turned p T m rs (reply-in vs x n) = given-out (T + n) m rs vs x (decide P p (T + n))

    -- The decision is looked at before the page is given out. Otherwise the session would
    -- stay until the next request (CA21B).
    given-out {h} T m rs vs x (keep       , p) = page vs T (state-in h x) m ∷ pages p T (held h x) rs
    given-out {h} T m rs vs x (discard h′ , p) = page vs T (state-in h x) m ∷ pages p T (away h′) rs

    from-start : Keeping → State P → List Request → List (Page A)
    from-start h p = pages p 0 (held h (fresh h))
