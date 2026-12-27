{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28T, EXECUTABLE SUPPORT: what is printed for one line of the input. A line is
-- `<form> <t> <b> <c>` and then three numbers for each message: its kind, the slice it starts
-- from, 0 none, 1 ends, 2 whole, and its limit. Kind 0 is the answer to a request from where
-- the client stands (its slice is ignored), 1 a patch from that slice, 2 the same of another
-- query, 3 the same with a row that was forged.
--
--   form    l for each message the verdict and all rows after it, then what the client keeps
--           v how many rows there are, the sum of their second numbers, and what it keeps
--           c the same, but a patch that isn't vouched for is dropped
--           a the same for a client that gets all rows each time, and keeps the longest list
module CA28T.Program where

open import Kics.Base
open import Kics.Runtime using (Status; cut; exhausted)
open import Asking using (_&_)
open import CA13D.Arithmetic using (_≤ᵇ_; choose)
open import CA13D.General using (size)
open import CA24H.Even using (Paid; none; ends; whole)
open import CA27K.Program using (numbers; pairs; ending-of)
open import CA27L.Insert using (Edit; insert; apply)
open import CA28T.Accept
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

data Event : Set where
  here                : (limit : Nat) → Event
  told foreign forged : (base : Paid) (limit : Nat) → Event

events : List Nat → Maybe (List Event)
events []               = just []
events (k ∷ s ∷ l ∷ ns) with events ns
... | nothing = nothing
... | just es = add k (slice s)
  where
  slice : Nat → Maybe Paid
  slice 0 = just none
  slice 1 = just ends
  slice 2 = just whole
  slice _ = nothing
  add : Nat → Maybe Paid → Maybe (List Event)
  add 0 (just p) = just (here l ∷ es)
  add 1 (just p) = just (told p l ∷ es)
  add 2 (just p) = just (foreign p l ∷ es)
  add 3 (just p) = just (forged p l ∷ es)
  add _ _        = nothing
events (_ ∷ [])     = nothing
events (_ ∷ _ ∷ []) = nothing

another : Query → Query
another (adding t b c) = adding (suc t) b c

-- One row more, which has a wrong sum
with-wrong : Message → Message
with-wrong (patch (adding t b c) base new limit (insert n rows) s) = patch (adding t b c) base new limit (insert n ((suc t , 0) ∷ rows)) s

message : Query → Held → Event → Message
message q m (here limit)         = serve q (slice-of m) limit
message q m (told base limit)    = serve q base limit
message q m (foreign base limit) = serve (another q) base limit
message q m (forged base limit)  = with-wrong (serve q base limit)

-- Does a patch have to be vouched for?
module _ (strict : Bool) (q : Query) where

  passed : Bool → Held → Message → Step
  passed true  m r = accept q m r
  passed false m r = step m other (insert 0 [])

  play : Held → List Event → List Step
  on   : Step → List Event → List Step
  by   : Held → Message → List Event → List Step
  play m []       = []
  play m (e ∷ es) = by m (message q m e) es
  by m r es = on (passed (choose strict (vouched r) true) m r) es
  on (step m d e) es = step m d e ∷ play m es

slice-text : Paid → String
slice-text none  = "none"
slice-text ends  = "ends"
slice-text whole = "whole"

held-text : Held → String
held-text (held p k s) = slice-text p & " " & primShowNat k & " " & ending-of s & "\n"

verdict : Verdict → String
verdict taken     = "taken "
verdict no-rows   = "no-rows "
verdict other     = "other "
verdict stale     = "stale "
verdict gap       = "gap "
verdict overtaken = "overtaken "

listing : Held → List (Nat × Nat) → List Step → String
after-one : Held → Verdict → List (Nat × Nat) → List Step → String
listing m vs []                = held-text m
listing _ vs (step m d e ∷ ws) = after-one m d (apply e vs) ws
after-one m d vs ws = verdict d & pairs vs & ";" & listing m vs ws

total : (n s : Nat) → Held → List (Nat × Nat) → String
total n s m []             = primShowNat n & " " & primShowNat s & " " & held-text m
total n s m ((x , y) ∷ vs) = total (suc n) (s + y) m vs

summed : List Step → String
summed ws = total 0 0 (last nothing-yet ws) (handed [] ws)

-- The client without names. It is told all answers each time.
longest : Query → List (Nat × Nat) → List Event → List (Nat × Nat)
either  : Query → List (Nat × Nat) → List Event → Message → List (Nat × Nat)
longest q kept []       = kept
longest q kept (e ∷ es) = either q kept es (message q nothing-yet e)
either q kept es (patch _ _ _ _ (insert _ vs) _) = longest q (choose (size vs ≤ᵇ size kept) kept vs) es

run : Char → Query → List Event → String
run 'l' q es = listing nothing-yet [] (play false q nothing-yet es)
run 'v' q es = summed (play false q nothing-yet es)
run 'c' q es = summed (play true q nothing-yet es)
run 'a' q es = total 0 0 nothing-yet (longest q [] es)
run _   q es = "not a request\n"

respond : Char → Maybe (List Nat) → String
respond f (just (t ∷ b ∷ c ∷ ns)) with events ns
... | just es = run f (adding t b c) es
... | nothing = "not a request\n"
respond _ _ = "not a request\n"

program : String → String
program line = read (primStringToList line)
  where
  read : List Char → String
  read (f ∷ cs) = respond f (numbers (size cs) cs)
  read []       = "not a request\n"
