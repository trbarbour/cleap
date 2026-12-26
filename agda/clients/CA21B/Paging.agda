{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21B, the part that runs: a client that reads page after page, and may put the
-- search away between two pages. All that it saves then is one number, the transitions made
-- so far. It has the number from its counted replies alone (CA20I). No proof is here;
-- CA21B.Exact says that nothing changes for the reader.
--
-- The tree isn't an argument, but how it is built from a small `seed`. A tree remembers all
-- that was looked at, for as long as somebody holds its root. So a client that held the
-- root would keep more than the session that it put away.
module CA21B.Paging where

open import Kics.Base
open import Kics.Runtime using (Tree; Status; exhausted; cut)
open import CA11J.Rounds
open import CA20I.Counting using (Reply; reply; more-counted)

private variable
  A S : Set

-- What the client does after a page.
data After : Set where
  hold save : After

-- What it has between two pages: the search, or nothing but the number.
data Kept (A : Set) : Set where
  held  : Session A → Kept A
  saved : Kept A

-- A page, and the transitions made up to its end.
Page : Set → Set
Page A = List A × Nat

without-answers : List A × Session A → Session A
without-answers (_ , x) = x

module _ (build : S → Tree A) (first : Nat) where

  fresh : S → Session A
  fresh s = by-rounds first (build s)

  -- Everything up to the number, by one public request. T transitions give at most T
  -- answers, so it stops at the last of them (CA20J). Its answers were delivered before.
  go-back : S → Nat → Session A
  go-back s T = without-answers (more (T answers-within T) (fresh s))

  current : S → Nat → Kept A → Session A
  current s T (held x) = x
  current s T saved    = go-back s T

  -- Each page as soon as it is there. What is put away is gone before the next one is asked
  -- for: whether to hold or to save is looked at first, and not when the search goes on.
  pages : S → Nat → Kept A → List (Request × After) → List (Page A)
  turn  : S → List (Request × After) → After → Nat → Reply A → List (Page A)
  pages s T k []             = []
  pages s T k ((r , a) ∷ ps) = turn s ps a T (more-counted r (current s T k))
  turn s ps hold T (reply vs x n) = (vs , T + n) ∷ pages s (T + n) (held x) ps
  turn s ps save T (reply vs x n) = (vs , T + n) ∷ pages s (T + n) saved ps

  from-start : S → List (Request × After) → List (Page A)
  from-start s ps = pages s 0 (held (fresh s)) ps

  ----------------------------------------------------------------------
  -- A number that comes from outside may be none of this search. This is CA20J's `resume`
  -- without the answers: the last transition is made apart, if something is left for it.

  private
    last-one : List A × Session A → Maybe (Session A)
    last-by  : Status → Session A → Maybe (Session A)
    last-one (_ , x) = last-by (state-of x) x
    last-by exhausted x = nothing
    last-by cut       x = just (without-answers (more (1 answers-within 1) x))

  read-back : S → Nat → Maybe (Session A)
  read-back s zero    = just (fresh s)
  read-back s (suc T) = last-one (more (T answers-within T) (fresh s))

  -- One page of a client that has the number and nothing else, such as a new process.
  one-page : S → Nat → Request → Maybe (Page A)
  one-page s T r = go (read-back s T)
    where
    go : Maybe (Session A) → Maybe (Page A)
    page : Reply A → Page A
    page (reply vs _ n) = vs , T + n
    go nothing  = nothing
    go (just x) = just (page (more-counted r x))
