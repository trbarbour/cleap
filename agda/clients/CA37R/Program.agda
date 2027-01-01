{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37R, EXECUTABLE SUPPORT. Each line of the input is a request: a letter, then the budget for direct counting, and then CA36R's numbers (the client's
-- period, probes and credit, the turns with two budgets each, and the family). Each turn has the same direct budget.
--
--   R     this step's client, after the ordinary one
--   P     the same, for the first turn only, and without the excess in the lower limit
--   C     CA36R's turns, and then direct counting region by region, whatever they have found
--   W     CA36R's turns, and then direct counting of all blocks together
--   B     direct counting region by region, straight after the ordinary client. The turns don't matter
--   D     direct counting of all blocks together, with nothing before it
--
-- The reply: both limits, 1 if the rest was counted directly and else 0, how many tuples five were found to share, how many regions there are, how many
-- of them are open, the direct solves, and the empty ones among them. Then each region: how many blocks it has, which ones, 1 if it is open and else 0, its
-- limits, its direct solves and the empty ones. Then CA36R's reply for the sum. The newest block is 0.
module CA37R.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA15C.Finite using (size)
open import CA26F.Program using (_&_ ; numbers)
open import CA27F.Union using (Block ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each ; everyone)
open import CA30R.Ledger using (Ledger ; Limits ; from-to ; lowest ; highest)
open import CA30R.Program using (shown)
open import CA32D.Many using (if-gaining)
open import CA13H.Language using (Var)
open import CA33D.Classes using (all-singles)
open import CA34H.Cliques using (names)
open import CA34H.Program using (as-number)
open import CA36F.Batch using (by-frequency)
open import CA36R.Client using (State ; answers ; limits ; paid ; ledger ; stand ; module Turns)
open import CA36R.Program using (Request ; request ; read-all ; after-client ; in-numbers ; questions)
open import CA36D.Regions using (regions)
open import CA37F.Anchor using (Found ; shares ; module Stops)
open import CA37G.Packed renaming (State to Direct ; paid to paid-in-part) using (empty ; low ; high ; started)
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

private
  -- Each region: how many blocks it has, which ones, 1 if it is open and else 0, its limits, its direct solves, and the empty ones
  regions-too : List (List (Var n)) → List (Part j) → List Nat → List Nat
  regions-too []       ps       ns = ns
  regions-too (_ ∷ _)  []       ns = ns
  regions-too {n} (g ∷ gs) (p ∷ ps) ns = size g ∷ their g (by p (regions-too gs ps ns))
    where
    their : List (Var n) → List Nat → List Nat
    their []       ns = ns
    their (a ∷ as) ns = as-number a ∷ their as ns
    by : Part _ → List Nat → List Nat
    by (shut k)  ns = 0 ∷ told k (0 ∷ 0 ∷ ns)
    by (going S) ns = 1 ∷ low S ∷ high S ∷ paid-in-part S ∷ empty S ∷ ns

counted-so : Maybe (Found n) → List (List (Var n)) → Count j → List Nat → List Nat
counted-so f gs r ns = told (whole r) (1 ∷ found f ∷ size (parts r) ∷ open-ones (parts r) ∷ paid-in-all (parts r) ∷ empty-in-all (parts r) ∷ regions-too gs (parts r) ns)
  where
  found : Maybe (Found _) → Nat
  found nothing  = 0
  found (just f) = shares f

printed : Nat → Phase j n → List Nat
printed c (adding s)       = told (limits s) (0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ in-numbers c s)
printed c (counting s f r) = counted-so f (regions (ledger s)) r (in-numbers c s)

-- All blocks as one region, from given limits
as-one : Limits → Family (Block j) n → Nat → Count j
as-one k as d = direct d (count k (going (started (lowest k) (highest k) as) ∷ []))

served : Char → Nat → Request → String
served way d (request j n as p b c gs) = by way
  where
  ns = each tuples as
  everyone-else : List (List (Var n))
  everyone-else = names (everyone n) ∷ []
  budgets : List (Nat × Nat) → List Budget
  budgets []               = []
  budgets ((b , b₄) ∷ gs) = budget b b₄ d ∷ budgets gs
  module R = Resolve if-gaining by-frequency as ns
  module T = Turns by-frequency as ns
  module S = Stops by-frequency as ns (2 ∷ [])
  then : (Nat → State n → List Nat) → String
  then f = shown (after-client as p b c gs (λ _ t k _ qs → f (size qs) (T.begin t k qs)) ns)
  plain : Nat × Nat → State n → Phase j n
  plain g s = after (S.turn-unless g s)
    where
    after : State n × Maybe (Found n) → Phase j n
    after (s , just f)  = R.directly d (R.change s (just f) (limits s))
    after (s , nothing) = R.directly d (R.on-from s nothing (stand s))
  by : Char → String
  by 'R' = then λ c s → printed c (R.turns (budgets gs) (adding s))
  by 'P' = then λ c s → printed c (first-turn gs s)
    where
    first-turn : List (Nat × Nat) → State n → Phase j n
    first-turn []      s = adding s
    first-turn (g ∷ _) s = plain g s
  by 'C' = then λ c s → on c (T.turns gs s)
    where
    on : Nat → State n → List Nat
    on c s = printed c (R.directly d (R.change s nothing (limits s)))
  by 'W' = then λ c s → on c (T.turns gs s)
    where
    on : Nat → State n → List Nat
    on c s = counted-so nothing everyone-else (as-one (limits s) as d) (in-numbers c s)
  by 'B' = shown (after-client as p b c gs (λ _ t k _ qs → counted-so nothing (regions t) (direct d (begun if-gaining as ns t k)) (told k (4 ∷ size qs ∷ size qs ∷ questions qs (0 ∷ [])))) ns)
  by 'D' = shown (counted-so nothing everyone-else (as-one (from-to 0 (all-singles ns)) as d) (0 ∷ 0 ∷ 4 ∷ 0 ∷ 0 ∷ 0 ∷ []))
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
