{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34F, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its input. The verified core
-- doesn't import it. A request is a k and fourteen numbers: singles, pairs and triples, in the order of `Proper`. The answer is the
-- limits of CA33E's interval, and then the numbers in it that pass. They are listed, so this is for short intervals.
module CA34F.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA26F.Program using (_&_ ; numbers)
open import CA30R.Ledger using (lowest ; highest)
open import CA30R.Program using (shown)
open import CA33E.Interval
open import CA34F.Filter
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList)

served : List Nat → String
served (w ∷ x ∷ y ∷ z ∷ wx ∷ wy ∷ wz ∷ xy ∷ xz ∷ yz ∷ wxy ∷ wxz ∷ wyz ∷ xyz ∷ []) = shown (lowest (four-limits c) ∷ highest (four-limits c) ∷ candidates c)
  where c = proper w x y z wx wy wz xy xz yz wxy wxz wyz xyz
served _ = "not a request\n"

private
  long : List Char → Nat
  long []       = 0
  long (_ ∷ cs) = suc (long cs)

line : List Char → String
line ('k' ∷ cs) = by (numbers (suc (long cs)) cs)
  where
  by : Maybe (List Nat) → String
  by (just ns) = served ns
  by nothing   = "not a request\n"
line _          = "not a request\n"

program : String → String
program input = every (lines (primStringToList input))
  where
  every : List (List Char) → String
  every []       = ""
  every (l ∷ ls) = line l & every ls
