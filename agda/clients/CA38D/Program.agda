{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38D, EXECUTABLE SUPPORT. Each line of the input is a request: a letter, 1 for the cap or 0 for none, the direct budget of each turn, how many
-- turns follow with that direct budget alone, and then CA36R's numbers (the client's period, probes and credit, the turns with two budgets each, and the family).
--
--   R     CA37R's caller, after the ordinary client, with the cap as in Client or without it
--   B     direct counting region by region, straight after the ordinary client. Of the turns only the last ones matter, and one before them
--   D     direct counting of all blocks together, with nothing before it. The same
--   O     the ordinary client alone. It knows of no cap, but its last limits are cut if there is one
-- The reply is as in CA37R.Program.
--   U     `below`: then the numbers are j and an upper limit, and nothing else. The reply is one number.
module CA38D.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA15C.Finite using (size)
open import CA26F.Program using (_&_ ; numbers)
open import CA27F.Union using (tuples)
open import CA30E.Grow using (each ; everyone)
open import CA30R.Ledger using (Ledger ; Limits ; from-to)
open import CA30R.Program using (shown)
open import CA30R.Spend using (Question)
open import CA32D.Many using (if-gaining)
open import CA33D.Classes using (all-singles)
open import CA34H.Cliques using (names)
open import CA36D.Regions using (regions)
open import CA36F.Batch using (by-frequency)
open import CA36R.Program using (Request ; request ; read-all ; after-client ; questions)
open import CA37R.Client using (module Resolve)
open import CA37R.Parts using (Count ; begun ; direct)
open import CA37R.Program using (printed ; counted-so ; told ; as-one)
open import CA38D.Cap
open import CA38D.Client
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList)

private variable
  n : Nat

cut-if : Bool → Nat → Limits → Limits
cut-if true  j k = capped j k
cut-if false j k = k

served : Char → Bool → (each-turn further : Nat) → Request → String
served way cap d more (request j n as p b c gs) = by way
  where
  ns = each tuples as
  module C = Capped if-gaining by-frequency as ns
  module R = Resolve if-gaining by-frequency as ns

  budgets : List (Nat × Nat) → List Budget
  budgets ((a , b) ∷ gs) = budget a b d ∷ budgets gs
  budgets []             = on more
    where
    on : Nat → List Budget
    on zero    = []
    on (suc k) = budget 0 0 d ∷ on k

  caller : Bool → Ledger n → Limits → List (Question n) → Phase j n
  caller true  t k qs = C.turns (budgets gs) (C.begin t k qs)
  caller false t k qs = R.turns (budgets gs) (R.begin t k qs)

  -- Direct counting alone, in one turn and the further ones
  directly : Nat → Count j → Count j
  directly zero    c = direct d c
  directly (suc k) c = directly k (direct d c)

  sum-so : Limits → List (Question n) → List Nat
  sum-so k qs = told k (4 ∷ size qs ∷ size qs ∷ questions qs (0 ∷ []))

  by : Char → String
  by 'R' = shown (after-client as p b c gs (λ _ t k _ qs → printed (size qs) (caller cap t k qs)) ns)
  by 'B' = shown (after-client as p b c gs (λ _ t k _ qs → counted-so nothing (regions t) (directly more (begun if-gaining as ns t (cut-if cap j k))) (sum-so k qs)) ns)
  by 'D' = shown (counted-so nothing (names (everyone n) ∷ []) (directly more (as-one (cut-if cap j (from-to 0 (all-singles ns))) as 0)) (0 ∷ 0 ∷ 4 ∷ 0 ∷ 0 ∷ 0 ∷ []))
  by 'O' = shown (after-client as p b c gs (λ _ t k _ qs → told (cut-if cap j k) (0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ sum-so k qs)) ns)
  by _   = "not a request\n"

line : List Char → String
line []         = ""
line ('U' ∷ cs) = by (numbers (suc (size cs)) cs)
  where
  by : Maybe (List Nat) → String
  by (just (j ∷ h ∷ [])) = shown (below j h ∷ [])
  by _                   = "not a request\n"
line (e ∷ cs)   = by (numbers (suc (size cs)) cs)
  where
  answered : Bool → (d k : Nat) → Maybe Request → String
  answered cap d k nothing  = "not a request\n"
  answered cap d k (just q) = served e cap d k q
  by : Maybe (List Nat) → String
  by (just (0 ∷ d ∷ k ∷ ns)) = answered false d k (read-all ns)
  by (just (1 ∷ d ∷ k ∷ ns)) = answered true d k (read-all ns)
  by _                         = "not a request\n"

program : String → String
program input = every (lines (primStringToList input))
  where
  every : List (List Char) → String
  every []       = ""
  every (l ∷ ls) = line l & every ls
