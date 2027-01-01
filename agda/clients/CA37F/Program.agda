{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37F, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its input. The verified core doesn't import it. A line is
-- one of CA36R.Program's requests, with these letters:
--   1, 2, 3    CA35S's client, then CA36R's turns, and then a look with anchors of that many members: the first five that is found
--   U, V, W    the same, but all anchors are looked at, and the largest number counts
--   N          the client and the turns alone
--   O          the client alone
--   T, Q       the client, and then the turns of this step: before fours are paid, a look with one and then two members, or with two only
-- What is printed is CA36R's reply, and after it 0 if no five was found, or 1, the number that they share at least, and the five members.
module CA37F.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA15C.Finite using (size)
open import CA26F.Program using (_&_ ; numbers)
open import CA27F.Union using (Block ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Program using (shown)
open import CA34H.Program using (as-number)
open import CA36E.Quads using (five)
open import CA36F.Batch using (by-frequency)
open import CA36R.Client using (State ; ledger ; answers ; module Turns)
open import CA36R.Program using (Request ; request ; read-all ; after-client ; alone ; in-numbers)
open import CA37F.Anchor
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList)

private variable
  j n : Nat

found-too : Maybe (Found n) → List Nat
found-too nothing                              = 0 ∷ []
found-too (just (found (five a b c e o) k)) = 1 ∷ suc k ∷ as-number a ∷ as-number b ∷ as-number c ∷ as-number e ∷ as-number o ∷ []

module _ (as : Family (Block j) n) (ns : Family Nat n) where

  looked-after : Extent → List Nat → State n → Maybe (Found n)
  looked-after x rs s = search ns (ledger s) (answers s) x rs

  open Stops by-frequency as ns

  each-turn : List Nat → List (Nat × Nat) → State n → Maybe (Found n) → State n × Maybe (Found n)
  each-turn rs []       s f        = s , f
  each-turn rs (g ∷ gs) s (just f) = s , just f
  each-turn rs (g ∷ gs) s nothing  = on (turn-unless rs g s)
    where
    on : State n × Maybe (Found n) → State n × Maybe (Found n)
    on (s , f) = each-turn rs gs s f

served : Char → Request → String
served way (request j n as p b c gs) = by way
  where
  with-state : (Family Nat n → State n → State n × Maybe (Found n)) → String
  with-state f = shown (after-client as p b c gs (λ ns t k _ qs → printed (size qs) (f ns (Turns.begin by-frequency as ns t k qs))) (each tuples as))
    where
    printed : Nat → State n × Maybe (Found n) → List Nat
    printed c (s , f) = in-numbers c s ++ found-too f
  turned : (Family Nat n → State n → Maybe (Found n)) → String
  turned f = with-state λ ns s → after ns (Turns.turns by-frequency as ns gs s)
    where
    after : Family Nat n → State n → State n × Maybe (Found n)
    after ns s = s , f ns s
  look-with : Extent → Nat → String
  look-with x r = turned λ ns → looked-after as ns x (r ∷ [])
  by : Char → String
  by '1' = look-with first-one 1
  by '2' = look-with first-one 2
  by '3' = look-with first-one 3
  by 'U' = look-with widest 1
  by 'V' = look-with widest 2
  by 'W' = look-with widest 3
  by 'N' = turned λ _ _ → nothing
  by 'O' = shown (after-client as p b c gs (λ ns t best k qs → alone as p b c gs ns t best k qs ++ 0 ∷ []) (each tuples as))
  by 'T' = with-state λ ns s → each-turn as ns (1 ∷ 2 ∷ []) gs s nothing
  by 'Q' = with-state λ ns s → each-turn as ns (2 ∷ []) gs s nothing
  by _   = "not a request\n"

line : List Char → String
line []       = ""
line (e ∷ cs) = by (numbers (suc (size cs)) cs)
  where
  answered : Maybe Request → String
  answered nothing  = "not a request\n"
  answered (just q) = served e q

  by : Maybe (List Nat) → String
  by nothing   = "not a request\n"
  by (just ns) = answered (read-all ns)

program : String → String
program input = every (lines (primStringToList input))
  where
  every : List (List Char) → String
  every []       = ""
  every (l ∷ ls) = line l & every ls
