{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22P, EXECUTABLE SUPPORT: what is printed for one line of the input. A line is
-- `<engine><guard><demand> <i> <n> <t> <b> <c> <k> <m>`: the page of `n` payments behind the
-- first `i`, the target, the most coins of one and of two, the solver's budget, and the fuel.
--
--   engine  p the client                         g a page of CA20M's client
--           r the reference, with its own status
--           s the strict control, only for the fee
--           h the reference's payments one after the other, with the rule, only for the fee
--   guard   f with the fee    o `partial`, which asks for the ones only
--   demand  a the number of payments on the page and their coins
--           v the same, and the status
--           l the payments of the page in order, and the status
module CA22P.Program where

open import Kics.Base
open import Kics.Runtime using (Status; cut; exhausted; Outcome; answers; status)
open import Asking using (_&_)
open import CA12D.Program using (numbers)
open import CA18B.Fee using (fee)
open import CA18B.Syntax using (Guard)
open import CA20M.Client using (paid)
open import CA20M.Outside using (partial-guard; partial-of)
open import CA21M.Client using (Reply; reply; page)
open import CA21O.Source using (result)
open import CA22P.Client
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

-- The reference gives a record. This is opaque, so that Agda doesn't write the search once
-- for each part.
opaque
  paged-from : (i n : Nat) → Outcome (Nat × Nat) → Reply
  paged-from i n o = reply (page i n (answers o)) (status o)

run : Char → Char → (i n t b c k m : Nat) → Maybe Reply
run 'p' 'f' i n t b c k m = just (with-fee i n t b c k m)
run 'p' 'o' i n t b c k m = just (some (Guard.sum partial-guard) i n t b c k m)
run 'g' 'f' i n t b c k m = just (page-of i n (paid (Guard.sum fee) t b c k m))
run 'g' 'o' i n t b c k m = just (page-of i n (paid (Guard.sum partial-guard) t b c k m))
run 'r' 'f' i n t b c k m = just (paged-from i n (result t b c m))
run 'r' 'o' i n t b c k m = just (paged-from i n (partial-of t b c m))
run 's' 'f' i n t b c k m = just (strictly i n t b c k m)
run 'h' 'f' i n t b c k m = just (plainly i n t b c m)
run _   _   i n t b c k m = nothing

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
respond : Char → Char → Char → Maybe (List Nat) → String
respond e g d (just (m ∷ k ∷ c ∷ b ∷ t ∷ n ∷ i ∷ [])) = shown d (run e g i n t b c k m)
respond _ _ _ _                                       = "not a request\n"

program : String → String
program line = read (primStringToList line)
  where
  read : List Char → String
  read (e ∷ g ∷ d ∷ cs) = respond e g d (numbers 7 cs [])
  read _                = "not a request\n"
