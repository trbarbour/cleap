{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30O, what computes: two pages of CA29O are put together. The second has to answer the
-- same query, and to begin with the row that the first one names as the next. What follows the
-- longer page is said by the second one alone.
module CA30O.Join where

open import Kics.Base
open import CA29O.Page
open import Agda.Builtin.Nat using (_==_)

-- The question for the next page, with at most n rows
after : Page → Nat → Question
after (page (asks p t b c fuel _ _) _ next _ _) n = asks p t b c fuel next n

-- Both pages as one question
both : Question → Nat → Question
both (asks p t b c fuel start most) n = asks p t b c fuel start (most + n)

-- The equation, the bounds and the fuel
same-query : Question → Question → Bool
same-query (asks p t b c f _ _) (asks p′ t′ b′ c′ f′ _ _) = (p == p′) && ((t == t′) && ((b == b′) && ((c == c′) && (f == f′))))

data Joined : Set where
  joined-as   : Page → Joined
  other-query : Joined
  not-next    : Joined      -- a gap, or rows twice

join : Page → Page → Joined
join (page q vs next _ _) (page r ws next′ more′ end′) = by (same-query q r) (start-of r == next)
  where
  start-of most-of : Question → Nat
  start-of (asks _ _ _ _ _ start _) = start
  most-of  (asks _ _ _ _ _ _ most)  = most
  by : Bool → Bool → Joined
  by false _     = other-query
  by true  false = not-next
  by true  true  = joined-as (page (both q (most-of r)) (vs ++ ws) next′ more′ end′)

------------------------------------------------------------------------
-- Two ways to check two pages

data Answer : Set where
  right        : Page → Answer
  first-wrong  : Refusal → Answer
  second-wrong : Refusal → Answer
  whole-wrong  : Refusal → Answer
  not-joined   : Joined → Answer

one-by-one-with : Maybe Refusal → Maybe Refusal → Joined → Answer
one-by-one-with (just r) _        _             = first-wrong r
one-by-one-with nothing  (just r) _             = second-wrong r
one-by-one-with nothing  nothing  (joined-as l) = right l
one-by-one-with nothing  nothing  j             = not-joined j

-- Each page against its own question. The second question is made from the first page.
one-by-one : Question → Nat → Page → Page → Answer
one-by-one q n g h = one-by-one-with (verdict q g) (verdict (after g n) h) (join g h)

whole-with : Page → Maybe Refusal → Answer
whole-with l (just r) = whole-wrong r
whole-with l nothing  = right l

all-at-once-with : Question → Joined → Answer
all-at-once-with q (joined-as l) = whole-with l (verdict q l)
all-at-once-with q j             = not-joined j

-- Only the longer page, against the longer question
all-at-once : Question → Nat → Page → Page → Answer
all-at-once q n g h = all-at-once-with (both q n) (join g h)
