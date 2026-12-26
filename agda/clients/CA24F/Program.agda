{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24F, EXECUTABLE SUPPORT: what is printed for one line of the input. A line is
-- `<engine><demand> <i> <n> <t> <b> <c> <m>`: the page of `n` payments behind the first `i`,
-- the target, the most coins of one and of two, and the fuel.
--
--   engine  j the page computed at its place     s the slice of CA23M's list
--   demand  a the number of payments on the page and their coins
--           v the same, and the status
--           l the payments of the page in order, and the status
--           k how many payments the whole list has: by the formula (j), or by its length (s)
module CA24F.Program where

open import Kics.Base
open import Kics.Runtime using (Status; cut; exhausted)
open import Asking using (_&_)
open import CA12D.Program using (numbers)
open import CA23M.Client using (Reply; reply; by-arithmetic)
open import CA23M.Direct using (payments)
open import CA24F.Jump
open import CA24F.Right using (size)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

run : Char → (i n t b c m : Nat) → Maybe Reply
run 'j' i n t b c m = just (jumped i n t b c m)
run 's' i n t b c m = just (by-arithmetic i n t b c m)
run _   i n t b c m = nothing

number : Char → (t b c m : Nat) → Maybe Nat
number 'j' t b c m = just (how-many t b c m)
number 's' t b c m = just (size (payments t b c m))
number _   t b c m = nothing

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

shown-number : Maybe Nat → String
shown-number (just n) = primShowNat n & "\n"
shown-number nothing  = "not a request\n"

-- The numbers arrive with the last one first.
respond : Char → Char → Maybe (List Nat) → String
respond e 'k' (just (m ∷ c ∷ b ∷ t ∷ n ∷ i ∷ [])) = shown-number (number e t b c m)
respond e d   (just (m ∷ c ∷ b ∷ t ∷ n ∷ i ∷ [])) = shown d (run e i n t b c m)
respond _ _   _                                   = "not a request\n"

program : String → String
program line = read (primStringToList line)
  where
  read : List Char → String
  read (e ∷ d ∷ cs) = respond e d (numbers 6 cs [])
  read _            = "not a request\n"
