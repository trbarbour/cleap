{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23M, EXECUTABLE SUPPORT: what is printed for one line of the input. A line is
-- `<engine><demand> <i> <n> <t> <b> <c> <k> <m>`: the page of `n` payments behind the first
-- `i`, the target, the most coins of one and of two, the solver's budget, and the fuel.
--
--   engine  d the arithmetic list                g a page of CA20M's pruned client
--           h the search without pruning, one payment after the other, with the rule
--           r the reference, with its own status
--   demand  a the number of payments on the page and their coins
--           v the same, and the status
--           l the payments of the page in order, and the status
module CA23M.Program where

open import Kics.Base
open import Kics.Runtime using (Status; cut; exhausted; Outcome; answers; status)
open import Asking using (_&_)
open import CA12D.Program using (numbers)
open import CA21O.Source using (result)
open import CA23M.Client
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

-- The reference gives a record. This is opaque, so that Agda doesn't write the search once
-- for each part.
opaque
  paged-from : (i n : Nat) → Outcome (Nat × Nat) → Reply
  paged-from i n o = reply (page i n (answers o)) (status o)

run : Char → (i n t b c k m : Nat) → Maybe Reply
run 'd' i n t b c k m = just (by-arithmetic i n t b c m)
run 'g' i n t b c k m = just (pruned i n t b c k m)
run 'h' i n t b c k m = just (searched i n t b c m)
run 'r' i n t b c k m = just (paged-from i n (result t b c m))
run _   i n t b c k m = nothing

told : Status → String
told cut       = "cut\n"
told exhausted = "exhausted\n"

listed : List (Nat × Nat) → String
listed []             = ""
listed ((x , y) ∷ xs) = primShowNat x & "," & primShowNat y & " " & listed xs

total : Nat → Nat → List (Nat × Nat) → String
total n s []             = primShowNat n & " " & primShowNat s
total n s ((x , y) ∷ xs) = total (suc n) (s + (x + y)) xs

shown : Char → Maybe Reply → String
shown 'a' (just (reply xs s)) = total 0 0 xs & "\n"
shown 'v' (just (reply xs s)) = total 0 0 xs & " " & told s
shown 'l' (just (reply xs s)) = listed xs & told s
shown _   _                   = "not a request\n"

-- The numbers arrive with the last one first.
respond : Char → Char → Maybe (List Nat) → String
respond e d (just (m ∷ k ∷ c ∷ b ∷ t ∷ n ∷ i ∷ [])) = shown d (run e i n t b c k m)
respond _ _ _                                       = "not a request\n"

program : String → String
program line = read (primStringToList line)
  where
  read : List Char → String
  read (e ∷ d ∷ cs) = respond e d (numbers 7 cs [])
  read _            = "not a request\n"
