{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37S, what computes, first part: a queue for each region. CA37D reads all regions again before each probe. Here each region keeps
-- its limits and its next question, and both are worked out when somebody looks, and then once. An answer changes only
-- the queue of the region that has all members of the question. An empty pair can cut this region. Then the partition is read again from the ledger, and a region with
-- the same list of members keeps its queue.
--   Which question comes next also depends on two counters of the client, if it asks triples with a promise (CA33F). When these change, the next questions are
-- looked for again, and the limits stay.
module CA37S.Queues where

open import Kics.Base
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose)
open import CA15C.Finite using (size)
open import CA29D.Forest using (Family ; at)
open import CA30E.Grow using (each)
open import CA30R.Ledger using (Limits ; from-to)
open import CA30R.Spend using (Question ; pair ; triple)
open import CA31E.Resume using (meets)
open import CA31R.Client using (narrower)
open import CA32D.Many using (Choice)
open import CA33F.Tail using (Known ; ledger ; beyond ; asked ; Asked ; question)
open import CA34H.Cliques using (apart)
open import CA35S.Probes using (told ; probe)
open import CA35S.Triples using (Place ; look-for)
open import CA36D.Regions using (regions ; as-family ; limits-at ; plus)
open import CA36S.Kept using (has-all)
open import CA37D.Own using (part-of ; back-asked ; payer)
open import CA37D.Turns

private variable
  A B : Set
  m n : Nat

------------------------------------------------------------------------
-- 1. One queue

-- What a region asks next, and its place in its list after that
data Next (m : Nat) : Set where
  nothing-open : Next m
  next         : Asked m → Place m → Next m

data Queue (n : Nat) : Set where
  queue : (g : Region n) → Limits → Next (size g) → Queue n

members : Queue n → Region n
members (queue g _ _) = g

its-limits : Queue n → Limits
its-limits (queue _ k _) = k

-- CA37D's answer without its proofs. `Right` has them for each state.
without-proofs : {which : Choice m} {ns : Family Nat m} {t : Known m} → Asks which ns t → Next m
without-proofs (done _)     = nothing-open
without-proofs (asks q _ p) = next q p

map-list : (A → B) → List A → List B
map-list f []       = []
map-list f (a ∷ as) = f a ∷ map-list f as

equal : Nat → Nat → Bool
equal a b = choose (a ≤ᵇ b) (b ≤ᵇ a) false

module _ (which : {m : Nat} → Choice m) (ns : Family Nat n) where

  its-numbers : (g : Region n) → Family Nat (size g)
  its-numbers g = each (at ns) (as-family g)

  next-at : (g : Region n) → Known (size g) → Place (size g) → Next (size g)
  next-at g own p = without-proofs (asks-next which (its-numbers g) own p)

  new-queue : Known n → List (Held n) → Region n → Queue n
  new-queue t hs g = with-own (part-of t (as-family g))
    where
    with-own : Known (size g) → Queue n
    with-own own = queue g (limits-at which (its-numbers g) (ledger own)) (next-at g own (place-of g hs))

  all-queues : Known n → List (Held n) → List (Queue n)
  all-queues t hs = map-list (new-queue t hs) (regions (ledger t))

  ----------------------------------------------------------------------
  -- 2. After an answer. `t` is the ledger before it, and `u` the one behind it with the places of that time.

  same-counts : (t u : Known n) → Bool
  same-counts t u = choose (equal (beyond t) (beyond u)) (equal (asked t) (asked u)) false

  module _ (t u : Known n) (hs : List (Held n)) where

    counted-anew : Bool → Queue n → Queue n
    counted-anew true  w             = w
    counted-anew false (queue g k _) = queue g k (next-at g (part-of u (as-family g)) (place-of g hs))

    -- The queue with just these members in this order, or a new one
    found : Region n → List (Queue n) → Queue n
    found g []                     = new-queue u hs g
    found g (w@(queue h _ _) ∷ ws) = by (the-same h g)
      where
      by : Maybe (size h ≡ size g) → Queue n
      by (just _) = counted-anew (same-counts t u) w
      by nothing  = found g ws

    renewed : Question n → List (Queue n) → Region n → Queue n
    renewed q ws g = choose (has-all g q) (new-queue u hs g) (found g ws)

    -- Only an empty pair can change the partition. If a pair was empty before and is asked all the same, we don't rely on anything.
    regions-now : Question n → List (Queue n) → List (Region n)
    regions-now (pair a b)     ws = choose (choose (apart (ledger t) a b) true (choose (apart (ledger t) b a) true (apart (ledger u) a b))) (regions (ledger u)) (map-list members ws)
    regions-now (triple _ _ _) ws = map-list members ws

    after-answer : Question n → List (Queue n) → List (Queue n)
    after-answer q ws = map-list (renewed q ws) (regions-now q ws)

------------------------------------------------------------------------
-- 3. Whose turn it is

-- Who pays, and the certificate's place afterwards, as in CA37D
data Chosen (n : Nat) : Set where
  nobody : Chosen n
  this   : Asked n → Turns n → Chosen n

first-open : Turns n → List (Queue n) → Chosen n
first-open s []                                = nobody
first-open s (queue g _ nothing-open ∷ ws) = first-open s ws
first-open s (queue g _ (next q p) ∷ ws)   = this (back-asked (as-family g) q) (turns (whole s) (book (at (as-family g) (payer q)) (booked s)) (remember g p (places s)))

ranked-queues : Policy → Turns n → List (Queue n) → List (Queue n)
ranked-queues policy s = in-order (λ w → rank policy (booked s) (members w))

module _ (policy : Policy) (ns : Family Nat n) (t : Known n) (s : Turns n) where

  -- With one region: CA35S's certificate for the whole ledger
  in-the-whole : Chosen n
  in-the-whole = by (look-for ns t (whole s))
    where
    by : _ → Chosen n
    by (told _)      = nobody
    by (probe q _ p) = this q (turns p (book (payer q) (booked s)) (places s))

  chosen : List (Queue n) → Chosen n
  chosen ws@(_ ∷ _ ∷ _) = first-open s (ranked-queues policy s ws)
  chosen _              = in-the-whole

------------------------------------------------------------------------
-- 4. The limits

sum-of : List (Queue n) → Limits
sum-of []                  = from-to 0 0
sum-of (queue _ k _ ∷ ws) = plus k (sum-of ws)

-- One region tells nothing new, as in CA36D.
cut-with : List (Queue n) → Limits → Limits
cut-with ws@(_ ∷ _ ∷ _) k = narrower k (sum-of ws)
cut-with _              k = k

by-queues : List (Queue n) → Limits → Limits
by-queues ws k = choose (meets k) k (cut-with ws k)
