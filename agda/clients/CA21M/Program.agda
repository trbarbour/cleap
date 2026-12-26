{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21M, EXECUTABLE SUPPORT: what is printed for one line of the input. A line is
-- `<engine><demand> <i> <n> <t> <b> <c> <k> <m>`: the page of `n` payments behind the first
-- `i`, the target, the most coins of one and of two, the solver's budget, and the fuel.
--
--   engine  p the client                         s the strict control
--           g the payments of CA19G's walk, with the rule
--           r the reference, with its own status  q the reference's payments, with the rule
--           h the reference's payments one after the other, with the rule
--   demand  a the number of payments on the page and their sum
--           v the same, and the status
--           l the payments of the page in order, and the status
module CA21M.Program where

open import Kics.Base
open import Kics.Runtime using (Status; cut; exhausted; Outcome; answers; status)
open import Asking using (_&_)
open import CA11H.Workload using (tied) renaming (result to outcome-of)
open import CA12D.Program using (numbers)
open import CA19H.Rule using (rule)
open import CA21M.Client
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

-- The reference gives a record. These are opaque, so that Agda doesn't write the search once
-- for each part. They take the parts by name, so none is asked for that isn't used.
opaque
  paged-from : (i n : Nat) → Outcome (Nat × Nat) → Reply
  paged-from i n o = reply (page i n (answers o)) (status o)

  paged-with : (i n : Nat) → Outcome (Nat × Nat) → Status → Reply
  paged-with i n o s = reply (page i n (answers o)) s

run : Char → (i n t b c k m : Nat) → Maybe Reply
run 'p' i n t b c k m = just (some i n t b c k m)
run 's' i n t b c k m = just (strictly i n t b c k m)
run 'g' i n t b c k m = just (reply (page i n (at-once t b c k m)) (rule b c m))
run 'r' i n t b c k m = just (paged-from i n (outcome-of tied t b c m))
run 'q' i n t b c k m = just (paged-with i n (outcome-of tied t b c m) (rule b c m))
run 'h' i n t b c k m = just (reply (page i n (unpruned t b c m)) (rule b c m))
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
