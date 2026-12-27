{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27K, EXECUTABLE SUPPORT: what is printed for one line of the input. A line is
-- `<rule><form> <p> <t> <b> <c>` and then three numbers for each event: its kind, its start
-- and its limit. Kind 0 is a request from where the client stands (its start is ignored), 1 a
-- reply for that start, 2 the same of another query.
--
--   rule    s strict      t trimming      k a client without marks, which keeps the longest list
--   form    l for each event the verdict and the rows handed on, then the mark
--           v rows handed on, the sum of their coins, and the mark
module CA27K.Program where

open import Kics.Base
open import Kics.Runtime using (Status; cut; exhausted)
open import Asking using (number; _&_)
open import CA13D.Arithmetic using (_≤ᵇ_; choose)
open import CA13D.General using (size)
open import CA27K.Accept
open import CA27K.Paid
open import CA27K.Client
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

-- All numbers of a line. The fuel is the length of the line.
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

events : List Nat → Maybe (List Event)
events []               = just []
events (k ∷ s ∷ l ∷ ns) with events ns
... | nothing = nothing
... | just es = add k
  where
  add : Nat → Maybe (List Event)
  add 0 = just (here l ∷ es)
  add 1 = just (told s l ∷ es)
  add 2 = just (foreign s l ∷ es)
  add _ = nothing
events (_ ∷ [])     = nothing
events (_ ∷ _ ∷ []) = nothing

ending-of : Status → String
ending-of cut       = "cut"
ending-of exhausted = "exhausted"

mark-text : Mark → String
mark-text (mark n k s) = primShowNat n & " " & primShowNat k & " " & ending-of s & "\n"

pairs : List (Nat × Nat) → String
pairs []             = ""
pairs ((x , y) ∷ vs) = primShowNat x & "," & primShowNat y & " " & pairs vs

verdict : Verdict → String
verdict taken  = "taken "
verdict other  = "other "
verdict stale  = "stale "
verdict gap    = "gap "
verdict partly = "partly "

listing : Mark → List (Step (Nat × Nat)) → String
listing m []                 = mark-text m
listing _ (step m d vs ∷ ws) = verdict d & pairs vs & ";" & listing m ws

-- The rows are used up as they come.
total  : (n s : Nat) → Mark → List (Step (Nat × Nat)) → String
within : (n s : Nat) → Mark → List (Nat × Nat) → List (Step (Nat × Nat)) → String
total n s m []                 = primShowNat n & " " & primShowNat s & " " & mark-text m
total n s _ (step m _ vs ∷ ws) = within n s m vs ws
within n s m []             ws = total n s m ws
within n s m ((x , y) ∷ vs) ws = within (suc n) (s + y) m vs ws

-- The client without marks. It is told all answers each time.
longest : Query → List (Nat × Nat) → List Event → List (Nat × Nat)
either  : Query → List (Nat × Nat) → List Event → Message Query (Nat × Nat) → List (Nat × Nat)
longest q kept []       = kept
longest q kept (e ∷ es) = either q kept es (reply trimming q nothing-yet e)
either q kept es (message _ _ _ vs _) = longest q (choose (size vs ≤ᵇ size kept) kept vs) es

run : Char → Char → Query → List Event → String
run 's' 'l' q es = listing nothing-yet (play strict q nothing-yet es)
run 't' 'l' q es = listing nothing-yet (play trimming q nothing-yet es)
run 's' 'v' q es = total 0 0 nothing-yet (play strict q nothing-yet es)
run 't' 'v' q es = total 0 0 nothing-yet (play trimming q nothing-yet es)
run 'k' 'v' q es = total 0 0 nothing-yet (step nothing-yet taken (longest q [] es) ∷ [])
run _   _   q es = "not a request\n"

respond : Char → Char → Maybe (List Nat) → String
respond r f (just (p ∷ t ∷ b ∷ c ∷ ns)) with events ns
... | just es = run r f (paying p t b c) es
... | nothing = "not a request\n"
respond _ _ _ = "not a request\n"

program : String → String
program line = read (primStringToList line)
  where
  read : List Char → String
  read (r ∷ f ∷ cs) = respond r f (numbers (size cs) cs)
  read _            = "not a request\n"
