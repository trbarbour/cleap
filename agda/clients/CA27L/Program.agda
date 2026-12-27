{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27L, EXECUTABLE SUPPORT: what is printed for one line of the input. A line is
-- `<engine><form> <t> <b> <c>` and then the limits, one after the other.
--
--   engine  e insertions into the client's list      w the whole list by arithmetic each time
--           s the whole list by the generated search each time
--   form    l for each limit the state, the place, the new rows and the status, then the
--             client's list (engine e only)
--           v rows told in all, then the length of the client's list, the sum of its x, and the last status
--           r whether each list is recognised, by its state (engine w only)
module CA27L.Program where

open import Kics.Base
open import Kics.Runtime using (Status; cut; exhausted; Outcome; outcome; answers; status)
open import Asking using (number; _&_)
open import CA13D.General using (size)
open import CA23N.Query using (result)
open import CA24H.Even
open import CA27L.Insert
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

-- All numbers of a line. The first argument is the length of the line.
numbers : (length : Nat) → List Char → Maybe (List Nat)
numbers zero    []         = just []
numbers zero    (_ ∷ _)    = nothing
numbers (suc k) []         = just []
numbers (suc k) (' ' ∷ cs) with number cs
... | nothing         = nothing
... | just (n , rest) with numbers k rest
...   | nothing = nothing
...   | just ns = just (n ∷ ns)
numbers (suc k) (_ ∷ _)    = nothing

told : Status → String
told cut       = "cut"
told exhausted = "exhausted"

name : Paid → String
name none  = "none "
name ends  = "ends "
name whole = "whole "

rows : List (Nat × Nat) → String
rows []             = ""
rows ((x , y) ∷ vs) = primShowNat x & "," & primShowNat y & " " & rows vs

listing : List (Nat × Nat) → List Update → String
listing vs []                               = rows vs & "\n"
listing vs (update p (insert n new) s ∷ us) = name p & primShowNat n & " " & rows new & told s & ";" & listing (apply (insert n new) vs) us

total : (sent n s : Nat) → Status → List (Nat × Nat) → String
total sent n s z []             = primShowNat sent & " " & primShowNat n & " " & primShowNat s & " " & told z & "\n"
total sent n s z ((x , _) ∷ vs) = total sent (suc n) (s + x) z vs

-- Insertions: the rows told are counted, and the list is kept.
inserting : Nat → Status → List (Nat × Nat) → List Update → String
inserting sent z vs []                               = total sent 0 0 z vs
inserting sent _ vs (update _ (insert n new) s ∷ us) = inserting (sent + size new) s (apply (insert n new) vs) us

-- The whole list each time: it replaces the one before.
replacing : (Nat → Outcome (Nat × Nat)) → Nat → Status → List (Nat × Nat) → List Nat → String
replaced  : (Nat → Outcome (Nat × Nat)) → Nat → Outcome (Nat × Nat) → List Nat → String
replacing all sent z vs []       = total sent 0 0 z vs
replacing all sent _ _  (l ∷ ls) = replaced all sent (all l) ls
replaced all sent (outcome vs s) ls = replacing all (sent + size vs) s vs ls

-- What a client has to do that is given a list without its state
checking : (t b c : Nat) → List Nat → String
checking t b c []       = "\n"
checking t b c (l ∷ ls) = said (recognise t b c (listed (paid t b c l) t b c)) & checking t b c ls
  where
  said : Maybe Paid → String
  said nothing  = "unknown "
  said (just p) = name p

respond : Char → Char → Maybe (List Nat) → String
respond 'e' 'l' (just (t ∷ b ∷ c ∷ ls)) = listing [] (asks none t b c ls)
respond 'e' 'v' (just (t ∷ b ∷ c ∷ ls)) = inserting 0 cut [] (asks none t b c ls)
respond 'w' 'v' (just (t ∷ b ∷ c ∷ ls)) = replacing (direct t b c) 0 cut [] ls
respond 'w' 'r' (just (t ∷ b ∷ c ∷ ls)) = checking t b c ls
respond 's' 'v' (just (t ∷ b ∷ c ∷ ls)) = replacing (result t b c) 0 cut [] ls
respond _   _   _                       = "not a request\n"

program : String → String
program line = read (primStringToList line)
  where
  read : List Char → String
  read (e ∷ f ∷ cs) = respond e f (numbers (size cs) cs)
  read _            = "not a request\n"
