{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20M, EXECUTABLE SUPPORT: what is printed for one line of the input. A line is
-- `<engine><guard><demand> <t> <b> <c> <k> <m>`: the target, the most coins of one and of
-- two, the budget of the solver, and the fuel.
--
--   engine  p the client      s the same walk, always settled      r the search of the tree
--   guard   f with the fee    o `partial`, which asks for the ones only
--   demand  l all payments in order, and the status                e the status alone
module CA20M.Program where

open import Kics.Base
open import Kics.Runtime using (Status; cut; exhausted; Outcome; outcome; search)
open import Asking using (_&_)
open import CA12D.Program using (numbers)
open import CA18B.Fee using (fee; tree-of)
open import CA18B.Syntax using (Guard; Sum)
open import CA19G.Tools using (result)
open import CA20M.Client
open import CA20M.Outside using (partial-guard; partial-of)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

-- The reference gives a record. This is opaque, so that Agda doesn't write the search once
-- for each part.
opaque
  from : Outcome (Nat × Nat) → Pay
  from (outcome xs s) = result xs s

run : Char → Char → (t b c k m : Nat) → Maybe Pay
run 'p' 'f' t b c k m = just (with-fee t b c k m)
run 's' 'f' t b c k m = just (settled (Guard.sum fee) t b c k m)
run 'r' 'f' t b c k m = just (from (search m [] (tree-of t b c)))
run 'p' 'o' t b c k m = just (paid (Guard.sum partial-guard) t b c k m)
run 's' 'o' t b c k m = just (settled (Guard.sum partial-guard) t b c k m)
run 'r' 'o' t b c k m = just (from (partial-of t b c m))
run _   _   t b c k m = nothing

told : Status → String
told cut       = "cut\n"
told exhausted = "exhausted\n"

listed : List (Nat × Nat) → String
listed []             = ""
listed ((x , y) ∷ xs) = primShowNat x & "," & primShowNat y & " " & listed xs

shown : Char → Maybe Pay → String
shown 'l' (just (result xs s)) = listed xs & told s
shown 'e' (just (result xs s)) = told s
shown _   _                    = "not a request\n"

-- The numbers arrive with the last one first.
respond : Char → Char → Char → Maybe (List Nat) → String
respond e g d (just (m ∷ k ∷ c ∷ b ∷ t ∷ [])) = shown d (run e g t b c k m)
respond _ _ _ _                               = "not a request\n"

program : String → String
program line = read (primStringToList line)
  where
  read : List Char → String
  read (e ∷ g ∷ d ∷ cs) = respond e g d (numbers 5 cs [])
  read _                = "not a request\n"
