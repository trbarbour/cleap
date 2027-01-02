{-# OPTIONS --safe --cubical-compatible #-}

-- Executable support. Extend the landed CA38R driver for matched requests.
module CA39D.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA15C.Finite using (size)
open import CA26F.Program using (_&_ ; numbers)
open import CA27F.Union using (tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Program using (shown)
open import CA31P.Hints using (Hints)
open import CA32D.Many using (if-gaining)
open import CA34H.Program using (zeros-of)
open import CA36R.Program using (Request ; request ; read-all)
open import CA39D.Store using (off ; last ; all)
open import CA39D.Run using (answer)
import CA38R.Program as Baseline
open import CA38R.First
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList)

served : Char → Cap → (credit : Nat) → Request → String
served way c a q@(request j n as p _ _ _) = by way
  where
  run = answer as (each tuples as) (zeros-of as) p
  by : Char → String
  by 'N' = shown (run off c a)
  by 'B' = shown (run (last 8) c a)
  by 'U' = shown (run all c a)
  by w = Baseline.served w c a q

line : List Char → String
line []       = ""
line (e ∷ cs) = by (numbers (suc (size cs)) cs)
  where
  answered : Cap → (credit : Nat) → Maybe Request → String
  answered c a nothing  = "not a request\n"
  answered c a (just q) = served e c a q
  by : Maybe (List Nat) → String
  by (just (0 ∷ a ∷ ns)) = answered without a (read-all ns)
  by (just (1 ∷ a ∷ ns)) = answered with-cap a (read-all ns)
  by _                   = "not a request\n"

program : String → String
program input = every (lines (primStringToList input))
  where
  every : List (List Char) → String
  every []       = ""
  every (l ∷ ls) = line l & every ls
