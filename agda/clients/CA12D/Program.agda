{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA12D, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of
-- its input. The verified core doesn't import it. Requests:
--   w t b c fuel    the reference, by two draws and a test
--   s t b c fuel    the replay, from the interval
--   m t b c         the mathematical interface: `solutions` with all of them, or `impossible`
--   n t b c fuel    how many pairs the reference tests, and how many the solver looks at
module CA12D.Program where

open import Kics.Base
open import Kics.Runtime using (Outcome)
open import Meaning.Demand using (nat; _⊗_)
open import Asking using (number; showAll; showOutcome; _&_)
open import CA12D.Interval
open import CA12D.Replay
open import CA12D.Controls using (tried; candidates)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

numbers : (count : Nat) → List Char → List Nat → Maybe (List Nat)
numbers zero    []         ns = just ns
numbers zero    (_ ∷ _)    ns = nothing
numbers (suc k) (' ' ∷ cs) ns with number cs
... | just (n , rest) = numbers k rest (n ∷ ns)
... | nothing         = nothing
numbers (suc k) _          ns = nothing

print : Outcome Payment → String
print o = showOutcome (nat ⊗ nat) o

printSolved : {t b c : Nat} → Solved t b c → String
printSolved (solutions v vs _) = "solutions" & showAll (nat ⊗ nat) (v ∷ vs)
printSolved (impossible _)     = "impossible\n"

-- The numbers arrive with the last one first.
answer : Char → Maybe (List Nat) → String
answer 'w' (just (f ∷ c ∷ b ∷ t ∷ [])) = print (reference t b c f)
answer 's' (just (f ∷ c ∷ b ∷ t ∷ [])) = print (replay t b c f)
answer 'm' (just (c ∷ b ∷ t ∷ []))     = printSolved (solve t b c)
answer 'n' (just (f ∷ c ∷ b ∷ t ∷ [])) = primShowNat (tried b c f) & " " & primShowNat (candidates t b c) & "\n"
answer _   _                           = "not a request\n"

arity : Char → Nat
arity 'm' = 3
arity _   = 4

line : List Char → String
line []       = ""
line (c ∷ cs) = answer c (numbers (arity c) cs [])

lines : List Char → List (List Char)
lines []          = [] ∷ []
lines ('\n' ∷ cs) = [] ∷ lines cs
lines (c ∷ cs)    with lines cs
... | []     = (c ∷ []) ∷ []
... | l ∷ ls = (c ∷ l) ∷ ls

program : String → String
program input = each-line (lines (primStringToList input))
  where
  each-line : List (List Char) → String
  each-line []       = ""
  each-line (l ∷ ls) = line l & each-line ls
