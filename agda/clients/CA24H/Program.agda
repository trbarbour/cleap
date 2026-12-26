{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24H, EXECUTABLE SUPPORT: what is printed for one line of the input. A line is
-- `<engine><demand><form> <t> <b> <c> <m>`: the target, the bounds of x and of y, the fuel.
--
--   engine  d the arithmetic      h the search, one answer after the other, with the rule
--           r the reference, with its own status
--   demand  1 the first answer    a all    e the first and the last one
--   form    n how many and the sum of their first numbers    v the same, and the status
--           l the pairs in order, and the status
module CA24H.Program where

open import Kics.Base
open import Kics.Runtime using (Status; cut; exhausted)
open import Asking using (_&_)
open import CA12D.Program using (numbers)
open import CA23M.Client using (Reply; reply)
open import CA24H.Client
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

demand : Char → Maybe Demand
demand '1' = just first
demand 'a' = just all
demand 'e' = just two-ends
demand _   = nothing

run : Char → Demand → (t b c m : Nat) → Maybe Reply
run 'd' d t b c m = just (by-arithmetic d t b c m)
run 'h' d t b c m = just (one-by-one d t b c m)
run 'r' d t b c m = just (reference d t b c m)
run _   d t b c m = nothing

told : Status → String
told cut       = "cut\n"
told exhausted = "exhausted\n"

listing : List (Nat × Nat) → String
listing []             = ""
listing ((x , y) ∷ xs) = primShowNat x & "," & primShowNat y & " " & listing xs

total : Nat → Nat → List (Nat × Nat) → String
total n s []             = primShowNat n & " " & primShowNat s
total n s ((x , y) ∷ xs) = total (suc n) (s + x) xs

shown : Char → Maybe Reply → String
shown 'n' (just (reply xs s)) = total 0 0 xs & "\n"
shown 'v' (just (reply xs s)) = total 0 0 xs & " " & told s
shown 'l' (just (reply xs s)) = listing xs & told s
shown _   _                   = "not a request\n"

-- The numbers arrive with the last one first.
respond : Char → Maybe Demand → Char → Maybe (List Nat) → String
respond e (just d) f (just (m ∷ c ∷ b ∷ t ∷ [])) = shown f (run e d t b c m)
respond _ _        _ _                           = "not a request\n"

program : String → String
program line = read (primStringToList line)
  where
  read : List Char → String
  read (e ∷ d ∷ f ∷ cs) = respond e (demand d) f (numbers 4 cs [])
  read _                = "not a request\n"
