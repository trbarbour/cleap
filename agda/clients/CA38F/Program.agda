{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38F, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its input. The verified core doesn't import it. A line is a
-- letter, a number b, and then one of CA36R.Program's requests without its letter. CA35S's client and CA36R's turns come first. Then
--   N      nothing more
--   F, M   CA37F's look with anchors of two, the first five or the largest. b isn't used
--   S      this step's book, from the first b certificates for anchors of two
--   T      the same for anchors of one and two
--   L      how long the whole stream is for anchors of two. b isn't used
-- What is printed is CA36R's reply, and after it the number of entries, and for each the number that is shared at least and the five members. For L
-- there is one number.
module CA38F.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA15C.Finite using (size)
open import CA26F.Program using (_&_ ; numbers)
open import CA27F.Union using (Block ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Program using (shown)
open import CA34H.Program using (as-number)
open import CA36F.Batch using (by-frequency)
open import CA36R.Client using (State ; ledger ; answers ; module Turns)
open import CA36R.Program using (Request ; request ; read-all ; after-client ; in-numbers)
open import CA37F.Anchor using (Found ; Extent ; first-one ; widest ; search)
open import CA38F.Stream
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList)

private variable
  n : Nat

one-entry : Maybe (Found n) → Book n
one-entry nothing  = []
one-entry (just f) = certificate f ∷ []

entries-in-numbers : Book n → List Nat
entries-in-numbers []            = []
entries-in-numbers ((k , e) ∷ b) = e ∷ places k
  where
  places : List _ → List Nat
  places []       = entries-in-numbers b
  places (a ∷ as) = as-number a ∷ places as

served : Char → Nat → Request → String
served way budget (request j n as p b c gs) = by way
  where
  with-state : (Family Nat n → State n → List Nat) → String
  with-state f = shown (after-client as p b c gs (λ ns t k _ qs → printed (size qs) (f ns) (Turns.turns by-frequency as ns gs (Turns.begin by-frequency as ns t k qs))) (each tuples as))
    where
    printed : Nat → (State n → List Nat) → State n → List Nat
    printed c f s = in-numbers c s ++ f s
  a-book : (Family Nat n → State n → Book n) → String
  a-book f = with-state λ ns s → book (f ns s)
    where
    book : Book n → List Nat
    book b = size b ∷ entries-in-numbers b
  by : Char → String
  by 'N' = a-book λ ns s → []
  by 'F' = a-book λ ns s → one-entry (search ns (ledger s) (answers s) first-one (2 ∷ []))
  by 'M' = a-book λ ns s → one-entry (search ns (ledger s) (answers s) widest (2 ∷ []))
  by 'S' = a-book λ ns s → evidence ns (ledger s) (answers s) budget (2 ∷ [])
  by 'T' = a-book λ ns s → evidence ns (ledger s) (answers s) budget (1 ∷ 2 ∷ [])
  by 'L' = with-state λ ns s → size (stream ns (ledger s) (answers s) (rows-of ns (ledger s) (answers s) (2 ∷ []))) ∷ []
  by _   = "not a request\n"

line : List Char → String
line []       = ""
line (e ∷ cs) = by (numbers (suc (size cs)) cs)
  where
  answered : Nat → Maybe Request → String
  answered b nothing  = "not a request\n"
  answered b (just q) = served e b q

  by : Maybe (List Nat) → String
  by nothing         = "not a request\n"
  by (just [])       = "not a request\n"
  by (just (b ∷ ns)) = answered b (read-all ns)

program : String → String
program input = every (lines (primStringToList input))
  where
  every : List (List Char) → String
  every []       = ""
  every (l ∷ ls) = line l & every ls
