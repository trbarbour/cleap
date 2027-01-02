{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38S, EXECUTABLE SUPPORT. Each line of the input is a request: a letter, the budget for certificates, the budget for direct counting, and then
-- CA36R's numbers (the client's period, probes and credit, the turns with two budgets each, and the family).
--
--   S     this step's client, after the ordinary one. Each turn has the same budgets for certificates and for direct counting
--   G     the same, but only the last turn has the budget for direct counting
--   others: CA37R's ways, with its letters. The budget for certificates doesn't matter
--
-- The reply to S and G: how many certificates were looked at, how many entries the book has, and the best pivot's total. Then CA37R's reply, with 2 in
-- the third place if the evidence is being gathered.
module CA38S.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA15C.Finite using (size)
open import CA26F.Program using (_&_ ; numbers)
open import CA27F.Union using (Block ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Program using (shown)
open import CA32D.Many using (if-gaining)
open import CA36D.Regions using (regions)
open import CA36F.Batch using (by-frequency)
open import CA36R.Client using (State ; limits ; ledger)
open import CA36R.Program using (Request ; request ; read-all ; after-client ; in-numbers)
import CA37R.Program as Before
open Before using (told ; counted-so)
open import CA38E.Evidence using (best)
open import CA38S.Client
open import CA38S.Gather
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList)

private variable
  j n : Nat

of-evidence : Gathered n → List Nat → List Nat
of-evidence G ns = seen G ∷ size (book G) ∷ best (book G) ∷ ns

printed : Family Nat n → Nat → Phase j n → List Nat
printed {n} ns c (adding s)   = of-evidence {n} nothing-yet (told (limits s) (0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ in-numbers c s))
printed ns c (gathering s G)  = of-evidence G (told (limits-with ns s (book G)) (2 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ in-numbers c s))
printed ns c (counting s G r) = of-evidence G (counted-so nothing (regions (ledger s)) r (in-numbers c s))

served : Char → Nat → Nat → Request → String
served way e d q@(request j n as p b c gs) = by way
  where
  ns = each tuples as
  module R = Resolve if-gaining by-frequency as ns
  together at-the-end : List (Nat × Nat) → List Budget
  together []                       = []
  together ((b , b₄) ∷ gs)          = budget b e b₄ d ∷ together gs
  at-the-end []                     = []
  at-the-end ((b , b₄) ∷ [])        = budget b e b₄ d ∷ []
  at-the-end ((b , b₄) ∷ gs@(_ ∷ _)) = budget b e b₄ 0 ∷ at-the-end gs
  with-turns : List Budget → String
  with-turns bs = shown (after-client as p b c gs (λ _ t k _ qs → printed ns (size qs) (R.turns bs (R.begin t k qs))) ns)
  by : Char → String
  by 'S' = with-turns (together gs)
  by 'G' = with-turns (at-the-end gs)
  by way = Before.served way d q

line : List Char → String
line []       = ""
line (w ∷ cs) = by (numbers (suc (size cs)) cs)
  where
  answered : Nat → Nat → Maybe Request → String
  answered e d nothing  = "not a request\n"
  answered e d (just q) = served w e d q
  by : Maybe (List Nat) → String
  by (just (e ∷ d ∷ ns)) = answered e d (read-all ns)
  by _                    = "not a request\n"

program : String → String
program input = every (lines (primStringToList input))
  where
  every : List (List Char) → String
  every []       = ""
  every (l ∷ ls) = line l & every ls
