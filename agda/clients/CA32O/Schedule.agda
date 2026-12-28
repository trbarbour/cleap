{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32O, what computes: a reader that asks for pages of given lengths, one after the other, for a
-- finite list of lengths (the grants). It is CA31O's `fetch` with a list where that has one length and a
-- number of pages. It ends since the list does.
--
-- However it ends, it says what all pages so far say together, and which grants weren't used. So whoever
-- wants can go on from there: with the same grants, or with others.
module CA32O.Schedule where

open import Kics.Base
open import CA29O.Page
open import CA31O.Sequence

data Taken : Set where
  _then_       : List Row → Taken → Taken                          -- the rows of a page that passed
  no-more-rows : So-far → (unused : List Nat) → Taken              -- under this fuel
  used-up      : So-far → Taken                                    -- there are more rows
  no-grant     : So-far → (behind : List Nat) → Taken              -- the next grant is 0. Nobody was asked
  wrong        : Refusal → So-far → (unused : List Nat) → Taken    -- the next page is refused, and its grant is the first here

module _ (answer : Question → Page) where

  along      : List Nat → So-far → Taken
  along-if   : (more : Bool) → List Nat → So-far → Taken
  along-with : Maybe Refusal → (less-one : Nat) → List Nat → So-far → Page → Taken
  along ns s@(so-far _ _ more _) = along-if more ns s
  along-if false ns           s = no-more-rows s ns
  along-if true  []           s = used-up s
  along-if true  (zero ∷ ns)  s = no-grant s ns
  along-if true  (suc n ∷ ns) s = check (answer (next-question s (suc n)))
    where
    check : Page → Taken
    check h = along-with (verdict (next-question s (suc n)) h) n ns s h
  along-with (just r) n ns s h = wrong r s (suc n ∷ ns)
  along-with nothing  n ns s h = rows-of h then along ns (further s (suc n) h)

-- A sequence is for one fuel. For another there is a new one, with a new page of length 0 that is checked.
data Begun : Set where
  begun     : Taken → Begun
  not-begun : Refusal → Begun

from-zero : (Question → Page) → (p t b c fuel start : Nat) → List Nat → Begun
begun-if  : (Question → Page) → Maybe Refusal → List Nat → Page → Begun
from-zero answer p t b c fuel start ns = with-first (answer (asks p t b c fuel start 0))
  where
  with-first : Page → Begun
  with-first g = begun-if answer (verdict (asks p t b c fuel start 0) g) ns g
begun-if answer nothing  ns g = begun (along answer ns (without-rows g))
begun-if answer (just r) ns g = not-begun r

-- Whoever wants to go past grants of 0 takes them out first. They would have given nothing.
positives : List Nat → List Nat
positives []           = []
positives (zero ∷ ns)  = positives ns
positives (suc n ∷ ns) = suc n ∷ positives ns

-- What was given out, and what is said at the end
given : Taken → List Row
given (vs then x)        = vs ++ given x
given (no-more-rows _ _) = []
given (used-up _)        = []
given (no-grant _ _)     = []
given (wrong _ _ _)      = []

pages : Taken → Nat
pages (_ then x)         = suc (pages x)
pages (no-more-rows _ _) = 0
pages (used-up _)        = 0
pages (no-grant _ _)     = 0
pages (wrong _ _ _)      = 0

reached : Taken → So-far
reached (_ then x)         = reached x
reached (no-more-rows s _) = s
reached (used-up s)        = s
reached (no-grant s _)     = s
reached (wrong _ s _)      = s

unused : Taken → List Nat
unused (_ then x)          = unused x
unused (no-more-rows _ ns) = ns
unused (used-up _)         = []
unused (no-grant _ ns)     = zero ∷ ns
unused (wrong _ _ ns)      = ns
