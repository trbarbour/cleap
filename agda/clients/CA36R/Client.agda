{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36R, what computes: the last part of a count, for a ledger and safe limits that an ordinary client leaves behind. It has two budgets of
-- its own, one for pairs and triples that the sum still lacks, and one for fours. What it does in a turn:
--
--   1. If the limits meet, nothing is read and nothing is paid.
--   2. Otherwise CA36E's verdict is read. A number ends the work, and so do five members of which each four share something: then
--      this sum can't tell the number, and no further answer helps.
--   3. If pairs or triples are lacking, some of them are paid, as many as their budget says. One that has become known isn't.
--   4. If only fours are lacking, some of these candidates are paid, as many as the other budget says. CA36F solves them in groups.
--
-- After each payment the verdict is read again. A lower limit comes with it in any case. So if a budget ends too early, what was paid still
-- counts, and the limits stay safe. What was paid is kept, and another turn goes on from there.
module CA36R.Client where

open import Kics.Base
open import CA13D.Arithmetic using (choose)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA29D.Forest using (Family)
open import CA30R.Ledger using (Ledger ; Limits)
open import CA30R.Spend using (Question ; module Solve)
open import CA31E.Resume using (meets ; unasked)
open import CA33D.Classes using (Reading ; read ; all-singles)
open import CA36E.Quads public
open import CA36F.Batch using (Plan ; batch)

private variable
  A : Set
  j n : Nat

------------------------------------------------------------------------
-- 1. The verdict and its lower limit, from one reading of the ledger

both-of : Family Nat n → Ledger n → Answers n → Verdict n × Nat
both-of ns t st = from (all-groups t)
  where
  told : List (Four _) → Reading _ → Reading _ → Sum₄ _ → Verdict _ × Nat
  told fs P R S = decided (all-singles ns) (needed-fives fs (all-fives ns t st)) P R S , lower (all-singles ns) P R (total S)
  with-fours : Groups 4 _ → List (Four _) → Verdict _ × Nat
  with-fours g fs = told fs (read ns t (pairs-in g)) (read ns t (triples-in g)) (add-up ns t st fs)
  from : Groups 4 _ → Verdict _ × Nat
  from g = with-fours g (uncovered-in ns t g)

------------------------------------------------------------------------
-- 2. Where the count stands

data Stand (n : Nat) : Set where
  settled   : Stand n                                         -- the limits meet
  too-many  : Five n → Stand n                                -- each four of these share something
  lacks     : Question n → List (Question n) → Stand n        -- pairs and triples
  lacks₄    : Four n → List (Four n) → Stand n                -- only these fours

record State (n : Nat) : Set where
  constructor state
  field
    ledger  : Ledger n
    answers : Answers n             -- those for fours, the latest payment first
    limits  : Limits
    stand   : Stand n
    paid    : List (Question n)     -- pairs and triples, the latest one first
open State public

stand-of : Verdict n → Stand n
stand-of (number-is _)    = settled
stand-of (five-share f _) = too-many f
stand-of (lacking q qs)   = lacks q qs
stand-of (lacking₄ f fs)  = lacks₄ f fs

-- The lower limit alone may close the gap.
unless : Bool → Stand n → Stand n
unless true  _ = settled
unless false s = s

-- With a verdict, and limits that it has gone into
judged : Ledger n → Answers n → List (Question n) → Verdict n → Limits → State n
judged t st qs v k = state t st k (unless (meets k) (stand-of v)) qs

read-into : Ledger n → Answers n → Limits → List (Question n) → Verdict n × Nat → State n
read-into t st k qs (v , l) = judged t st qs v (closed-by v l k)

look-if : Family Nat n → Ledger n → Answers n → Limits → List (Question n) → Bool → State n
look-if ns t st k qs true  = state t st k settled qs
look-if ns t st k qs false = read-into t st k qs (both-of ns t st)

look : Family Nat n → Ledger n → Answers n → Limits → List (Question n) → State n
look ns t st k qs = look-if ns t st k qs (meets k)

------------------------------------------------------------------------
-- 3. Paying

first : Nat → List A → List A
first zero    _        = []
first (suc b) []       = []
first (suc b) (x ∷ xs) = x ∷ first b xs

with-replies : List (Four n) → List Nat → Answers n → Answers n
with-replies []       _        st = st
with-replies (f ∷ fs) []       st = st
with-replies (f ∷ fs) (v ∷ vs) st = (f , v) ∷ with-replies fs vs st

-- `how` groups the fours. It decides nothing else.
module Turns (how : List (Four n) → Plan n) (as : Family (Block j) n) (ns : Family Nat n) where
  open Solve joint tuples as ns using (solved)

  -- One that a payment before it has answered costs nothing.
  pay    : Nat → List (Question n) → Ledger n → List (Question n) → Ledger n × List (Question n)
  pay-if : Nat → Question n → List (Question n) → Ledger n → List (Question n) → Bool → Ledger n × List (Question n)
  pay zero    _        t ps = t , ps
  pay (suc b) []       t ps = t , ps
  pay (suc b) (q ∷ qs) t ps = pay-if b q qs t ps (unasked ns t q)
  pay-if b q qs t ps true  = pay b qs (solved t q) (q ∷ ps)
  pay-if b q qs t ps false = pay (suc b) qs t ps

  pay₄ : List (Four n) → Answers n → Answers n
  pay₄ fs st = with-replies fs (batch as (how fs) fs) st

  -- Pairs and triples, if any are lacking
  threes : Nat → State n → State n
  threes zero    s = s
  threes (suc b) s = by (stand s)
    where
    after : Ledger n × List (Question n) → State n
    after (t , ps) = look ns t (answers s) (limits s) ps
    by : Stand n → State n
    by (lacks q qs) = after (pay (suc b) (q ∷ qs) (ledger s) (paid s))
    by _            = s

  -- Fours, if nothing else is lacking
  fours : Nat → State n → State n
  fours zero    s = s
  fours (suc b) s = by (stand s)
    where
    by : Stand n → State n
    by (lacks₄ f fs) = look ns (ledger s) (pay₄ (first (suc b) (f ∷ fs)) (answers s)) (limits s) (paid s)
    by _             = s

  turn : Nat × Nat → State n → State n
  turn (b , b₄) s = fours b₄ (threes b s)

  turns : List (Nat × Nat) → State n → State n
  turns []       s = s
  turns (g ∷ gs) s = turns gs (turn g s)

  -- `ps`: the pairs and triples that were paid before
  begin : Ledger n → Limits → List (Question n) → State n
  begin t k ps = look ns t [] k ps
