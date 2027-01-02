{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38R, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its input. The verified core doesn't import it. A request is a letter,
-- 1 for the cap or 0 for none, the credit for everything, and then CA36R.Program's numbers, of which only the client's period and the family matter:
--   S     at once                A     client first
-- The small letters print only both limits and what was spent, the large ones CA38K.Program's reply. The newest block is 0.
module CA38R.Program where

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
open import CA38K.Program using (in-full ; in-short)
open import CA38R.First
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList)

served : Char → Cap → (credit : Nat) → Request → String
served way c a (request j n as p _ _ _) = by way
  where
  outcome : Way → Outcome j n
  outcome w = with-hints (zeros-of as) (each tuples as)
    where
    with-hints : Hints n → Family Nat n → Outcome j n
    with-hints zs ns = Run.run if-gaining as ns zs p w c a
  by : Char → String
  by 'S' = shown (in-full (outcome at-once))
  by 'A' = shown (in-full (outcome client-first))
  by 's' = shown (in-short (outcome at-once))
  by 'a' = shown (in-short (outcome client-first))
  by _   = "not a request\n"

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
