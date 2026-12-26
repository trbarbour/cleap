{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23D, a compiled client. A line of its input is
--
--   <way><tree> <n> <first> <store> <number> <credit> <event> <event> ...
--
-- It begins from that number, with that credit for all its replays, of the search by rounds
-- of that tree from the limit `first`. For each event it prints a line: what is shown, and
-- after a stroke the transitions charged.
--
--   store   l  the list         c  the compressed one
--   event   w<n>      goes on with the replay, for at most n transitions
--           p<k>,<q>  a page: k answers within q transitions
--           l, c      abandons what it has, and begins again with that store
--   tree    h  one answer, 0, of price n, beside trees of height 40 that only fail (CA14G.Workloads)
--           c  a complete tree of height n whose leaves are all the answer 1 (the same)
--           k  a complete tree of height n, whose answers are computed and all differ (CA17D.Workloads)
--           d  the tree of nine transitions (CA23D.Compared), whatever n is
--   way     n  CA23D.Limited
--           r  gets its credit back at each move (CA23D.Compared). Wrong on purpose
--
-- No proof is imported.
module CA23D.Program where

open import Kics.Base
open import Kics.Runtime using (Tree)
open import Asking using (number; _&_)
open import CA10F.Program using (showStatus)
open import CA14G.Workloads using (hidden; flood)
open import CA17D.Workloads using (broom; close)
open import CA11J.Rounds using (_answers-within_)
open import CA11J.RoundsStores using (Keeping; list; compressed)
open import CA21D.Reading using (Read; read; too-long; no-number) renaming (number to is-number)
open import CA23D.Limited
open import CA23D.Compared using (nine; show-reset)
open import Agda.Builtin.Char using (Char; primCharToNat)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

values : List Nat → String
values []       = ""
values (v ∷ vs) = primShowNat v & " " & values vs

said : Shown Nat → String
said (answered vs T st) = "answered " & values vs & "up to " & primShowNat T & " " & showStatus st
said there              = "there"
said (suspended m)      = "suspended " & primShowNat m
said (out-of-credit m)  = "out of credit " & primShowNat m
said no-such-number     = "no such number"

lines : List (Shown Nat × Nat) → String
lines []             = ""
lines ((o , n) ∷ os) = said o & " | " & primShowNat n & "\n" & lines os

------------------------------------------------------------------------
-- Reading

tree : Char → Maybe (Nat → Tree Nat)
tree 'h' = just (λ n → hidden n 40 [])
tree 'c' = just (λ n → flood n [])
tree 'k' = just (λ n → broom 0 (close n))
tree 'd' = just (λ _ → nine)
tree _   = nothing

way : Char → Maybe ((Nat → Tree Nat) → (first n : Nat) → Keeping → (credit : Nat) → List Event → Nat → List (Shown Nat × Nat))
way 'n' = just λ build first n h C es T → show-all build first n es (begun build first n h T C)
way 'r' = just λ build first n h C es T → show-reset C build first n es (begun build first n h T C)
way _   = nothing

store : Char → Maybe Keeping
store 'l' = just list
store 'c' = just compressed
store _   = nothing

-- The words of a line.
words : List Char → List (List Char)
words cs = go cs []
  where
  back : List Char → List Char → List Char
  back []       ds = ds
  back (c ∷ cs) ds = back cs (c ∷ ds)
  go : List Char → List Char → List (List Char)
  go []         w = back w [] ∷ []
  go ('\n' ∷ _) w = back w [] ∷ []
  go (' ' ∷ cs) w = back w [] ∷ go cs []
  go (c ∷ cs)   w = go cs (c ∷ w)

only : Maybe (Nat × List Char) → Maybe Nat
only (just (n , [])) = just n
only _               = nothing

event : List Char → Maybe Event
event ('w' ∷ cs) with only (number cs)
... | just w  = just (work w)
... | nothing = nothing
event ('p' ∷ cs) with number cs
... | just (k , ',' ∷ ds) with only (number ds)
...   | just q  = just (page (k answers-within q))
...   | nothing = nothing
event ('p' ∷ cs) | _ = nothing
event (c ∷ []) with store c
... | just h  = just (move-to h)
... | nothing = nothing
event _ = nothing

events : List (List Char) → Maybe (List Event)
events []       = just []
events (w ∷ ws) with event w | events ws
... | just e | just es = just (e ∷ es)
... | _      | _       = nothing

codes : List Char → List Nat
codes []       = []
codes (c ∷ cs) = primCharToNat c ∷ codes cs

none : String
none = "not a request\n"

program : String → String
program input = begin-with (words (primStringToList input))
  where
  started : (Nat → List (Shown Nat × Nat)) → Read → String
  started f (is-number T) = lines (f T)
  started f too-long      = "too long\n"
  started f no-number     = "no number\n"

  begin-with : List (List Char) → String
  begin-with ((w ∷ t ∷ []) ∷ n ∷ first ∷ (h ∷ []) ∷ T ∷ C ∷ es) with way w | tree t | only (number n) | only (number first) | store h | only (number C) | events es
  ... | just f | just build | just n | just m | just h | just C | just es = started (f build m n h C es) (read 40 (codes T))
  ... | _      | _          | _      | _      | _      | _      | _       = none
  begin-with _ = none
