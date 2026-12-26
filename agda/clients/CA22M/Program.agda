{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22M, a compiled client. A line of its input is
--
--   <way><tree> <n> <first> <store> <number> <event> <event> ...
--
-- It begins from that stored number, 0 at the very beginning, of the search by rounds of
-- that tree from the limit `first`. For each event it prints one line.
--
--   store   l  the list         c  the compressed one
--   event   a<w>      one call of the check, with at most w transitions
--           p<k>,<q>  a page: k answers within q transitions
--           l, c      puts the search away, and begins again with that store
--   tree    h  one answer, 0, of price n, beside trees of height 40 that only fail (CA14G.Workloads)
--           c  a complete tree of height n whose leaves are all the answer 1 (the same)
--           k  a complete tree of height n, whose answers are computed and all differ (CA17D.Workloads)
--   way     n  CA22M.Client
--           b  begins the check again at each call, with the allowances so far together. It
--              prints the same, and makes transitions again
--           f  saves only the transitions since the last restart. Wrong on purpose
--
-- No proof is imported.
module CA22M.Program where

open import Kics.Base
open import Kics.Runtime using (Tree)
open import Asking using (number; _&_)
open import CA10F.Program using (showStatus)
open import CA14G.Workloads using (hidden; flood)
open import CA17D.Workloads using (broom; close)
open import CA11J.Rounds using (_answers-within_)
open import CA11J.RoundsStores using (Keeping; list; compressed)
open import CA21D.Reading using (Read; read; too-long; no-number) renaming (number to is-number)
open import CA22M.Client
open import Agda.Builtin.Char using (Char; primCharToNat)
open import Agda.Builtin.Nat using (_-_)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

values : List Nat → String
values []       = ""
values (v ∷ vs) = primShowNat v & " " & values vs

line : Shown Nat → String
line (answered vs T st) = values vs & "| " & primShowNat T & " " & showStatus st & "\n"
line there              = "there\n"
line (missing m)        = "missing " & primShowNat m & "\n"
line no-such-number     = "no such number\n"

lines : List (Shown Nat) → String
lines []       = ""
lines (o ∷ os) = line o & lines os

------------------------------------------------------------------------
-- The other two ways

module _ (build : Nat → Tree Nat) (first n : Nat) where

  again : Event → Client Nat → Step Nat
  again (allow w) (checking h T r x) = step build first n (allow ((T - suc r) + w)) (from-number build first n h T)
  again e         c                  = step build first n e c

  all-again  : List Event → Client Nat → List (Shown Nat)
  then-again : List Event → Step Nat → List (Shown Nat)
  all-again []       c = []
  all-again (e ∷ es) c = then-again es (again e c)
  then-again es (o then c) = o ∷ all-again es c

  -- `since` is the number at the last restart.
  forgetful : List Event → (since : Nat) → Client Nat → List (Shown Nat)
  then-on   : List Event → (since : Nat) → Step Nat → List (Shown Nat)
  forgetful []               since c             = []
  forgetful (move-to h ∷ es) since (ready _ T _) = then-on es (T - since) (seen (from-number build first n h (T - since)))
  forgetful (e ∷ es)         since c             = then-on es since (step build first n e c)
  then-on es since (o then c) = o ∷ forgetful es since c

------------------------------------------------------------------------
-- Reading

tree : Char → Maybe (Nat → Tree Nat)
tree 'h' = just (λ n → hidden n 40 [])
tree 'c' = just (λ n → flood n [])
tree 'k' = just (λ n → broom 0 (close n))
tree _   = nothing

way : Char → Maybe ((Nat → Tree Nat) → (first n : Nat) → Keeping → Nat → List Event → List (Shown Nat))
way 'n' = just λ build first n h T es → show-all build first n es (from-number build first n h T)
way 'b' = just λ build first n h T es → all-again build first n es (from-number build first n h T)
way 'f' = just λ build first n h T es → forgetful build first n es 0 (from-number build first n h T)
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
event ('a' ∷ cs) with only (number cs)
... | just w  = just (allow w)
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
  started : (Nat → List Event → List (Shown Nat)) → List Event → Read → String
  started f es (is-number T) = lines (f T es)
  started f es too-long      = "too long\n"
  started f es no-number     = "no number\n"

  begin-with : List (List Char) → String
  begin-with ((w ∷ t ∷ []) ∷ n ∷ first ∷ (h ∷ []) ∷ T ∷ es) with way w | tree t | only (number n) | only (number first) | store h | events es
  ... | just f | just build | just n | just m | just h | just es = started (f build m n h) es (read 40 (codes T))
  ... | _      | _          | _      | _      | _      | _       = none
  begin-with _ = none
