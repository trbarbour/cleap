{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25M, EXECUTABLE SUPPORT: what is printed for one line of the input. A line is
-- `<engine><form> <t> <b> <c> <fuel> <g> <k>`: the target, the bounds of ones and coins, the
-- fuel whose answers were received, and k grants of g each.
--
--   engine  n the new answers alone      p all answers by arithmetic, without those received
--           s all answers by the generated search, without those received
--   form    v updates, new answers, the sum of their coins, and the last status
--           l for each update its answers in order and its status
module CA25M.Program where

open import Kics.Base
open import Kics.Runtime using (Status; cut; exhausted)
open import Asking using (_&_)
open import CA12D.Program using (numbers)
open import CA23M.Client using (Reply; reply)
open import CA25M.Client
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

run : Char → (t b c fuel g k : Nat) → Maybe (List Reply)
run 'n' t b c fuel g k = just (by-news t b c fuel g k)
run 'p' t b c fuel g k = just (by-prefix t b c fuel g k)
run 's' t b c fuel g k = just (by-search t b c fuel g k)
run _   t b c fuel g k = nothing

told : Status → String
told cut       = "cut"
told exhausted = "exhausted"

pairs : List (Nat × Nat) → String
pairs []             = ""
pairs ((x , y) ∷ vs) = primShowNat x & "," & primShowNat y & " " & pairs vs

listing : List Reply → String
listing []                = "\n"
listing (reply vs s ∷ rs) = pairs vs & told s & ";" & listing rs

-- Updates, answers and coins so far
total : (k n s : Nat) → Status → List Reply → String
within : (k n s : Nat) → Status → List (Nat × Nat) → List Reply → String
total k n s z []                = primShowNat k & " " & primShowNat n & " " & primShowNat s & " " & told z & "\n"
total k n s z (reply vs w ∷ rs) = within (suc k) n s w vs rs
within k n s z []             rs = total k n s z rs
within k n s z ((x , y) ∷ vs) rs = within k (suc n) (s + y) z vs rs

shown : Char → Maybe (List Reply) → String
shown 'v' (just rs) = total 0 0 0 cut rs
shown 'l' (just rs) = listing rs
shown _   _         = "not a request\n"

-- The numbers arrive with the last one first.
respond : Char → Char → Maybe (List Nat) → String
respond e f (just (k ∷ g ∷ fuel ∷ c ∷ b ∷ t ∷ [])) = shown f (run e t b c fuel g k)
respond _ _ _                                      = "not a request\n"

program : String → String
program line = read (primStringToList line)
  where
  read : List Char → String
  read (e ∷ f ∷ cs) = respond e f (numbers 6 cs [])
  read _            = "not a request\n"
