{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33F, what computes: CA32R's client, with a stop in the tail. When CA31R's questions are
-- over, CA32D names for each member the triples of its choice of earlier members. The choice
-- promises some discount if each of these triples has only what is certain. An answer above that
-- makes the promise smaller, by the difference. As soon as it is no more than the discount that
-- counts already, no answer for the rest of these triples can help. So they are dropped.
--
-- What is still promised beyond that discount is kept as one number beside the ledger. So a look
-- costs no read of the ledger. `group` says how many more triples follow each look: with 0 there
-- is a look before every triple but the first, and with a large number there is none.
--
-- The questions of CA31R come first, as before, and the tail is made again until it is empty.

module CA33F.Tail where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_ ; _==_)
open import CA13D.Arithmetic using (choose)
open import CA13H.Language using (Var)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA29D.Forest using (Family ; at)
open import CA30E.Grow using (each ; everyone)
open import CA30E.Plan using (in-order)
open import CA30R.Ledger
open import CA30R.Spend using (Question ; triple ; module Solve)
open import CA31D.Two using (Near ; near ; possible)
open import CA31E.Resume using (answered ; unasked)
open import CA31P.Hints using (Hints)
open import CA31R.Client
open import CA31R.Tight using (Step ; asked-in ; one-each)
open import CA32D.Many using (Choice ; Shared ; kept ; lows ; best-of ; sure)
open import CA32E.Apart using (Way)
open import CA32E.Ready using (module Zeros ; with-zeros)
open import CA32R.Combined using (many-bounds)

private variable
  A B : Set
  j m n : Nat

every : (A → B) → List A → List B
every f []       = []
every f (x ∷ xs) = f x ∷ every f xs

------------------------------------------------------------------------
-- 1. What is known, and what is asked

record Known (n : Nat) : Set where
  constructor known
  field
    ledger : Ledger n
    beyond : Nat        -- what the choice at work still promises beyond the discount that counts
    asked  : Nat        -- how many of its triples were asked since the last look
open Known public

data Role : Set where
  opens   : Nat → Role  -- the first triple of a choice, and what this choice promises beyond
  looks   : Role        -- asked only if something is still promised
  follows : Nat → Role  -- asked only if this is the number of triples since the last look

data Asked (n : Nat) : Set where
  plain  : Question n → Asked n
  wanted : Role → (certainly : Nat) → (a b c : Var n) → Asked n

question : Asked n → Question n
question (plain q)          = q
question (wanted _ _ a b c) = triple a b c

still-wanted : Nat → Nat → Role → Bool
still-wanted beyond asked (opens _)   = true
still-wanted beyond asked looks       = 0 < beyond
still-wanted beyond asked (follows i) = asked == i

-- What is promised is looked at first. Only then the ledger is read.
worth : Family Nat n → Known n → Asked n → Bool
worth ns t (plain q)          = unasked ns (ledger t) q
worth ns t (wanted r _ a b c) = choose (still-wanted (beyond t) (asked t) r) (choose (answered (ledger t) (triple a b c)) false true) false

promised : Nat → Role → Nat
promised beyond (opens k)   = k
promised beyond looks       = beyond
promised beyond (follows _) = beyond

since-look : Role → Nat
since-look (opens _)   = 1
since-look looks       = 1
since-look (follows i) = suc i

module Answer {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) where
  open Solve meet number xs ns using (solved)

  learn : Known n → Asked n → Known n
  learn t (plain q)          = known (solved (ledger t) q) (beyond t) (asked t)
  learn t (wanted r s a b c) = with-answer (number (meet (meet (at xs a) (at xs b)) (at xs c)))
    where
    with-answer : Nat → Known _
    with-answer v = known (triple-solved (ledger t) a b c v) (promised (beyond t) r - (v - s)) (since-look r)

------------------------------------------------------------------------
-- 2. The tail

-- Two earlier members, and what is certain of them together with X
record Both (n : Nat) : Set where
  constructor both
  field
    certainly    : Nat
    later sooner : Near n
open Both public

both-with : Shared n → Near n → List (Near n) → List (Both n) → List (Both n)
both-with over a []       ps = ps
both-with over a (b ∷ bs) ps = both (over a b) a b ∷ both-with over a bs ps

all-both : Shared n → List (Near n) → List (Both n)
all-both over []       = []
all-both over (a ∷ as) = both-with over a as (all-both over as)

total : List (Both n) → Nat
total []       = 0
total (p ∷ ps) = total ps + certainly p

module _ (which : Choice n) (group : Nat) (ns : Family Nat n) (t : Ledger n) where

  -- If the answer can be more than what is certain
  can-cost : Both n → Bool
  can-cost p = certainly p < possible t (later p) (sooner p)

  module _ (x : Var n) (qs : List (Asked n)) where

    as-question : Role → Both n → Asked n
    as-question r p = wanted r (certainly p) (fst (sooner p)) (fst (later p)) x

    -- `more`: how many follow before the next look. `i`: how many there were since the last one
    go-on : (more i : Nat) → List (Both n) → List (Asked n)
    go-on more i []       = qs
    go-on more i (p ∷ ps) = choose (can-cost p) (put more) (go-on more i ps)
      where
      put : Nat → List (Asked n)
      put zero       = as-question looks p ∷ go-on group 1 ps
      put (suc more) = as-question (follows i) p ∷ go-on more (suc i) ps

    -- The first one isn't one that has its answer. Otherwise nobody would open the choice.
    open-with : Nat → List (Both n) → List (Asked n)
    open-with k []       = qs
    open-with k (p ∷ ps) = choose (can-cost p) (choose (answered t (triple (fst (sooner p)) (fst (later p)) x)) (open-with k ps) (as-question (opens k) p ∷ go-on group 1 ps)) (open-with k ps)

    -- What is certain is read once for each two members of the choice.
    of-choice : (discount : Nat) → List (Near n) → List (Asked n)
    of-choice discount cs = from (all-both (sure which ns t x) cs)
      where
      from : List (Both n) → List (Asked n)
      from ps = by ((lows cs - total ps) - discount)
        where
        by : Nat → List (Asked n)
        by zero    = qs
        by (suc k) = open-with (suc k) ps

  of-member : Var n → List (Near n) → List (Asked n) → List (Asked n)
  of-member x as qs = of-choice x qs (best-of which t as) (kept (which (sure which ns t x) as) as)

  -- The first member of the plan comes first.
  of-all : Family (Var n) m → List (Asked n) → List (Asked n)
  of-all {zero}  _        qs = qs
  of-all {suc m} (ps , x) qs = of-all ps (of-member x (near t ps x) qs)

  tail : List (Asked n)
  tail = of-all (in-order (planned t) (everyone n)) []

------------------------------------------------------------------------
-- 3. The client

or-else : List A → List A → List A
or-else []       rs = rs
or-else (q ∷ qs) _  = q ∷ qs

module _ (which : Choice n) (group : Nat) (ns : Family Nat n) where

  bounds-of : Known n → Limits
  bounds-of t = many-bounds which ns (ledger t)

  in-round : Step → Known n → List (Asked n)
  in-round r t = every plain (asked-in ns r (ledger t))

  -- The tail only if CA31R's client has no question any more
  one-then-tail : Known n → List (Asked n)
  one-then-tail t = or-else (every plain (one-each ns (ledger t))) (tail which group ns (ledger t))

module Dropping (which : Choice n) (group : Nat) {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) (steps : List Step) (period : Maybe Nat) where

  open Clients Step (worth ns) public
  open Between (bounds-of which group ns) (in-round which group ns) (one-then-tail which group ns) period public
  open Given (Answer.learn meet number xs ns) public

  -- `zs` are the pairs that are apart.
  start : Hints n → Client
  start zs = opened steps (known (with-zeros zs (fresh ns)) 0 0)

-- For blocks: the pairs `tried` are tested, and no solve is paid for that.
module _ (which : Choice n) (group : Nat) (way : Way j) (tried : Hints n) (steps : List Step) (period : Maybe Nat) where

  after-parts : List Nat → Family (Block j) n → Limits
  after-parts parts as = from (each tuples as) (Zeros.proved way as tried)
    where
    from : Family Nat n → Hints n → Limits
    from ns zs = C.best (fst (C.add-all parts (C.start zs , 0)))
      where
      module C = Dropping which group joint tuples as ns steps period
