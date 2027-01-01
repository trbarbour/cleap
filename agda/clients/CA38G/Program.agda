{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38G, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its input. The verified core doesn't import it. A line is the letter T
-- and then CA36R.Program's numbers, from which the family and the first budget of each turn are read. It prints
--   both limits, the solves and the empty ones after the turns, and then the same four after one turn with the sum of the budgets, and
--   for each entry of `paid-log` with that sum the choice and its number of tuples. A choice is printed as a number: 1 for the oldest block, 2 for the
--   next one, then 4 and so on, added together.
module CA38G.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA15C.Finite using (size)
open import CA26F.Program using (_&_ ; numbers)
open import CA27F.Union using (Block)
open import CA29D.Forest using (Family)
open import CA30R.Program using (shown)
open import CA36R.Program using (Request ; request ; read-all)
open import CA37G.Packed using (State ; low ; high ; paid ; empty ; unknown ; turn ; turns)
open import CA37G.Program using (firsts)
open import CA38G.Labels using (Choice)
open import CA38G.OfBlocks using (Entry ; paid-log)
open import CA38G.Turns using (credit)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList)

private variable
  j n : Nat

-- Of no use for more than about 60 blocks
as-number : Choice → Nat
as-number []           = 0
as-number (b ∷ bs)     = with-bit b (as-number bs)
  where
  with-bit : Bool → Nat → Nat
  with-bit true  k = suc (k + k)
  with-bit false k = k + k

told : State {j} → List Nat → List Nat
told S ns = low S ∷ high S ∷ paid S ∷ empty S ∷ ns

entries : List (Choice × Nat) → List Nat
entries []             = []
entries ((p , k) ∷ es) = as-number p ∷ k ∷ entries es

served : Request → String
served (request j n as _ _ _ gs) = by (firsts gs)
  where
  by : List Nat → String
  by bs = shown (told (turns bs (unknown as)) (told (turn (credit bs) (unknown as)) (entries (paid-log as (credit bs)))))

line : List Char → String
line ('T' ∷ cs) = by (numbers (suc (size cs)) cs)
  where
  answered : Maybe Request → String
  answered nothing  = "not a request\n"
  answered (just q) = served q
  by : Maybe (List Nat) → String
  by nothing   = "not a request\n"
  by (just ns) = answered (read-all ns)
line _          = "not a request\n"

program : String → String
program input = every (lines (primStringToList input))
  where
  every : List (List Char) → String
  every []       = ""
  every (l ∷ ls) = line l & every ls
