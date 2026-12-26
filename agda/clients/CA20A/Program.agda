{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20A, EXECUTABLE SUPPORT: what is printed for one line of the input. A line is
-- `<engine><demand> <t> <b> <c> <k> <m>`: the target, the most coins of one and of two,
-- the budget of the solver, and the fuel.
--
--   engine  f the client            r the reference, CA11H's search
--           u CA19G's search with today's discovery of unknowns, and its settled status
--           i the same with the index
--           d CA19H's direct client, which has the rule but no index
--           w x a the controls: the reference, the settled status, or the walk again first
--   demand  a the number of payments and their sum   v the same, and the status
--           s the status alone                       l all payments in order, and the status
module CA20A.Program where

open import Kics.Base
open import Kics.Runtime using (Status; cut; exhausted; Outcome; outcome)
open import Asking using (_&_)
open import CA11H.Workload using (tied) renaming (result to outcome-of)
open import CA12D.Program using (numbers)
open import CA19G.Tools using (result)
open import CA19G.Payment using (Pay; asked)
open import CA19H.Direct using (direct)
open import CA20A.Client
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

-- The older searches give a record. This is opaque, so that Agda doesn't write the search
-- once for each part.
opaque
  from : Outcome (Nat × Nat) → Pay
  from (outcome xs s) = result xs s

run : Char → (t b c k m : Nat) → Maybe Pay
run 'f' t b c k m = just (fast t b c k m)
run 'r' t b c k m = just (from (outcome-of tied t b c m))
run 'u' t b c k m = just (asked false false t b c k m)
run 'i' t b c k m = just (asked true false t b c k m)
run 'd' t b c k m = just (from (direct t b c k m))
run 'w' t b c k m = just (reference-first t b c k m)
run 'x' t b c k m = just (settlement-first t b c k m)
run 'a' t b c k m = just (walk-again t b c k m)
run _   t b c k m = nothing

ending : Status → String
ending cut       = "cut\n"
ending exhausted = "exhausted\n"

listed : List (Nat × Nat) → String
listed []             = ""
listed ((x , y) ∷ xs) = primShowNat x & "," & primShowNat y & " " & listed xs

total : Nat → Nat → List (Nat × Nat) → String
total n s []             = primShowNat n & " " & primShowNat s
total n s ((x , y) ∷ xs) = total (suc n) (s + (x + y)) xs

shown : Char → Maybe Pay → String
shown 'a' (just (result xs s)) = total 0 0 xs & "\n"
shown 'v' (just (result xs s)) = total 0 0 xs & " " & ending s
shown 's' (just (result xs s)) = ending s
shown 'l' (just (result xs s)) = listed xs & ending s
shown _   _                    = "not a request\n"

-- The numbers arrive with the last one first.
respond : Char → Char → Maybe (List Nat) → String
respond e d (just (m ∷ k ∷ c ∷ b ∷ t ∷ [])) = shown d (run e t b c k m)
respond _ _ _                               = "not a request\n"

program : String → String
program line = read (primStringToList line)
  where
  read : List Char → String
  read (e ∷ d ∷ cs) = respond e d (numbers 5 cs [])
  read _            = "not a request\n"
