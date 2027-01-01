{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37R, EXECUTABLE SUPPORT
module CA37R.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA15C.Finite using (size)
open import CA26F.Program using (_&_ ; numbers)
open import CA27F.Union using (Block ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger using (Ledger ; Limits ; from-to)
open import CA30R.Program using (shown)
open import CA32D.Many using (if-gaining)
open import CA36F.Batch using (by-frequency)
open import CA36R.Client using (State ; answers ; limits ; paid ; ledger ; stand ; module Turns)
open import CA36R.Program using (Request ; request ; read-all ; after-client ; in-numbers)
open import CA37F.Anchor using (Found ; shares)
open import CA37G.Packed renaming (State to Direct ; paid to paid-in-part) using (empty)
open import CA37R.Client
open import CA37R.Parts
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList)

private variable
  j n : Nat

empty-in-all : List (Part j) → Nat
empty-in-all []             = 0
empty-in-all (shut _ ∷ ps)  = empty-in-all ps
empty-in-all (going S ∷ ps) = empty S + empty-in-all ps

open-ones : List (Part j) → Nat
open-ones []             = 0
open-ones (shut _ ∷ ps)  = open-ones ps
open-ones (going S ∷ ps) = suc (open-ones ps)

told : Limits → List Nat → List Nat
told (from-to l h) ns = l ∷ h ∷ ns

-- Both limits, 1 if the rest is counted directly and else 0, how many tuples five were found to share, the regions, those among them that were open, the
-- direct solves, and the empty ones among them. Then CA36R's reply about the sum
printed : Nat → Phase j n → List Nat
printed c p = told (limits-now p) (by p)
  where
  found : Maybe (Found _) → Nat
  found nothing  = 0
  found (just f) = shares f
  by : Phase _ _ → List Nat
  by (adding s)       = 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ in-numbers c s
  by (counting s f r) = 1 ∷ found f ∷ size (parts r) ∷ open-ones (parts r) ∷ paid-in-all (parts r) ∷ empty-in-all (parts r) ∷ in-numbers c s

direct-first : List (Nat × Nat) → Nat
direct-first []             = 0
direct-first ((b , _) ∷ _) = b

served : Char → Nat → Request → String
served way d (request j n as p b c gs) = by way
  where
  ns = each tuples as
  budgets : List (Nat × Nat) → List Budget
  budgets []               = []
  budgets ((b , b₄) ∷ gs) = budget b b₄ d ∷ budgets gs
  module R = Resolve if-gaining by-frequency as ns
  module T = Turns by-frequency as ns
  by : Char → String
  by 'R' = shown (after-client as p b c gs (λ _ t k _ qs → printed (size qs) (R.turns (budgets gs) (R.begin t k qs))) ns)
  -- the sum as in CA36R, and then direct counting whatever is open
  by 'C' = shown (after-client as p b c gs (λ _ t k _ qs → then-direct (size qs) (T.turns gs (T.begin t k qs))) ns)
    where
    then-direct : Nat → State n → List Nat
    then-direct c s = printed c (R.directly d (R.change s nothing (limits s)))
  by _   = "not a request\n"

line : List Char → String
line []       = ""
line (e ∷ cs) = by (numbers (suc (size cs)) cs)
  where
  answered : Nat → Maybe Request → String
  answered d nothing  = "not a request\n"
  answered d (just q) = served e d q
  by : Maybe (List Nat) → String
  by (just (d ∷ ns)) = answered d (read-all ns)
  by _                = "not a request\n"

program : String → String
program input = every (lines (primStringToList input))
  where
  every : List (List Char) → String
  every []       = ""
  every (l ∷ ls) = line l & every ls
