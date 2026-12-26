{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19G, the measured program, as a function from a request to what is printed. A
-- request is `<engine><demand> <t> <b> <c> <k> <m>`:
--
--   engine  r the reference: CA11H's search, without hints
--           o CA18B's settled report, as it landed
--           p this step's search with today's discovery   i with the index
--           s with the summaries                          b with both
--   demand  a the number of answers and their sum
--           v the same, and the settled status
--           l every answer in its order, and the settled status
--   k, m    the budget of the solver at each hint or decision, and the fuel
module CA19G.Program where

open import Kics.Base
open import Kics.Runtime using (Status; cut; exhausted; Outcome; answers; status)
open import CA11H.Workload using (tied) renaming (result to outcome-of)
open import CA17D.Program using (numbers)
import CA18B.Payment as Landed
open import CA19G.Tools using (Result; result)
open import CA19G.Payment using (asked)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primStringAppend; primShowNat)

infixr 5 _&_
_&_ : String → String → String
_&_ = primStringAppend

ending : Status → String
ending cut       = "cut\n"
ending exhausted = "exhausted\n"

listed : List (Nat × Nat) → String
listed []             = ""
listed ((x , y) ∷ xs) = primShowNat x & "," & primShowNat y & " " & listed xs

total : Nat → Nat → List (Nat × Nat) → String
total n s []             = primShowNat n & " " & primShowNat s & " "
total n s ((x , y) ∷ xs) = total (suc n) (s + (x + y)) xs

shown : Char → Result (Nat × Nat) → String
shown 'a' (result xs s) = total 0 0 xs & "\n"
shown 'v' (result xs s) = total 0 0 xs & ending s
shown 'l' (result xs s) = listed xs & ending s
shown _   _             = "not a request\n"

-- The landed searches give a record, and it is computed once.
from : Outcome (Nat × Nat) → Result (Nat × Nat)
from o = result (answers o) (status o)

run : Char → (t b c k m : Nat) → Maybe (Result (Nat × Nat))
run 'r' t b c k m = just (from (outcome-of tied t b c m))
run 'o' t b c k m = just (from (Landed.settled-report t b c k m))
run 'p' t b c k m = just (asked false false t b c k m)
run 'i' t b c k m = just (asked true  false t b c k m)
run 's' t b c k m = just (asked false true  t b c k m)
run 'b' t b c k m = just (asked true  true  t b c k m)
run _   t b c k m = nothing

program : String → String
program input = read (primStringToList input)
  where
  print : Char → Maybe (Result (Nat × Nat)) → String
  print d nothing  = "not a request\n"
  print d (just r) = shown d r
  go : Char → Char → Maybe (List Nat) → String
  go e d (just (t ∷ b ∷ c ∷ k ∷ m ∷ [])) = print d (run e t b c k m)
  go e d _                               = "not a request\n"
  read : List Char → String
  read (e ∷ d ∷ ' ' ∷ cs) = go e d (numbers 4 cs)
  read _                  = "not a request\n"
