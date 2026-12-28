{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31O, what computes: any finite sequence of CA29O's pages, each checked when it arrives. The
-- rows of a page that passes can be used at once and are given out. What is kept is what all pages so far
-- say together, without their rows: the question that they answer, the next number, and both flags.
--
-- It begins with a page of length 0. So also the empty sequence has a next number and both flags, and
-- they were checked, too.
module CA31O.Sequence where

open import Kics.Base
open import Kics.Runtime using (Status)
open import CA29O.Page
open import CA30O.Join using (both; Joined; joined-as; other-query; not-next; join)

Row : Set
Row = Nat × Nat

data So-far : Set where
  so-far : (about : Question) (next : Nat) (more : Bool) (end : Status) → So-far

without-rows : Page → So-far
without-rows (page q _ next more end) = so-far q next more end

with-rows : So-far → List Row → Page
with-rows (so-far q next more end) vs = page q vs next more end

-- The question for the next n rows. The equation, the bounds and the fuel are those of all pages.
next-question : So-far → Nat → Question
next-question (so-far (asks p t b c fuel _ _) next _ _) n = asks p t b c fuel next n

-- After n more rows were asked for. The next number and both flags are the new page's.
further : So-far → Nat → Page → So-far
further (so-far q _ _ _) n (page _ _ next more end) = so-far (both q n) next more end

rows-of : Page → List Row
rows-of (page _ vs _ _ _) = vs

------------------------------------------------------------------------
-- A given sequence

-- What a reader sees, as it arrives
data Reading : Set where
  _then_ : List Row → Reading → Reading
  ends   : So-far → Reading
  wrong  : Refusal → Reading            -- the next page is refused. All rows before it are right

read      : So-far → List (Nat × Page) → Reading
read-with : Maybe Refusal → So-far → Nat → Page → List (Nat × Page) → Reading
read s []             = ends s
read s ((n , h) ∷ hs) = read-with (verdict (next-question s n) h) s n h hs
read-with (just r) s n h hs = wrong r
read-with nothing  s n h hs = rows-of h then read (further s n h) hs

data Opened : Set where
  opened     : Reading → Opened
  not-opened : Refusal → Opened

-- With the page of length 0 at its start, checked like the others
from-start : (p t b c fuel start : Nat) → Page → List (Nat × Page) → Opened
opened-if  : Maybe Refusal → Page → List (Nat × Page) → Opened
from-start p t b c fuel start g hs = opened-if (verdict (asks p t b c fuel start 0) g) g hs
opened-if nothing  g hs = opened (read (without-rows g) hs)
opened-if (just r) g hs = not-opened r

-- All rows, and what the pages say together, if all of them were right. The rows are put one after the
-- other from the last page to the first, so none is copied twice.
behind : List Row → Maybe (List Row × So-far) → Maybe (List Row × So-far)
behind vs (just (ws , s)) = just (vs ++ ws , s)
behind vs nothing         = nothing

collected : Reading → Maybe (List Row × So-far)
collected (vs then r) = behind vs (collected r)
collected (ends s)    = just ([] , s)
collected (wrong _)   = nothing

page-in : Maybe (List Row × So-far) → Maybe Page
page-in (just (vs , s)) = just (with-rows s vs)
page-in nothing         = nothing

in-one : Reading → Maybe Page
in-one r = page-in (collected r)

------------------------------------------------------------------------
-- As long as there are rows

-- Pages are asked for in turn, `grant` rows each, from someone who answers questions.
data Fetching : Set where
  _then_         : List Row → Fetching → Fetching
  no-more-rows   : So-far → Fetching    -- under this fuel. Whether the search has ended is the other flag
  more-rows      : So-far → Fetching    -- all pages that were allowed are made
  standing-still : So-far → Fetching    -- there are more rows, and pages of length 0 don't get there
  wrong          : Refusal → Fetching

module _ (answer : Question → Page) where

  fetch      : (pages grant : Nat) → So-far → Fetching
  fetch-if   : Bool → (pages grant : Nat) → So-far → Fetching
  fetch-with : Maybe Refusal → (pages less-one : Nat) → So-far → Page → Fetching
  fetch pages grant s@(so-far _ _ more _) = fetch-if more pages grant s
  fetch-if false pages       grant   s = no-more-rows s
  fetch-if true  pages       zero    s = standing-still s
  fetch-if true  zero        (suc n) s = more-rows s
  fetch-if true  (suc pages) (suc n) s = check (answer (next-question s (suc n)))
    where
    check : Page → Fetching
    check h = fetch-with (verdict (next-question s (suc n)) h) pages n s h
  fetch-with (just r) pages n s h = wrong r
  fetch-with nothing  pages n s h = rows-of h then fetch pages (suc n) (further s (suc n) h)

------------------------------------------------------------------------
-- For comparison: all pages are put together by CA30O's join, and then the long page is checked once

all-joined : Page → List Page → Joined
all-joined g []       = joined-as g
all-joined g (h ∷ hs) = by (join g h)
  where
  by : Joined → Joined
  by (joined-as l) = all-joined l hs
  by j             = j
