{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24I, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is one of CA23G's queries, a way,
-- the width n of a block, how many blocks m come before it, the fuel, and then a schedule:
-- `0` asks for the status, and `q + 1` for a page of at most q answers. So `gn 10 60 70 2 0 0`
-- asks for one answer, and then twice for the status.
--
--   n  the session     o  CA19B's solver, whose outcome is kept as a whole
--   r  CA23G's reader, which goes through a page twice and prices all blocks for each status
--   e  the control: the solver's list, turned round twice     s  the search
module CA24I.Program where

open import Kics.Base
open import Kics.Runtime using (Decisions ; Status ; exhausted ; cut ; Outcome ; answers ; status ; search)
open import Asking using (number ; _&_)
open import CA12D.Program using (lines)
open import CA19B.Plan
open import CA23G.Program using (Query ; query ; query-of ; shown-bits ; bad)
open import CA24I.Session
open import CA24I.Right using (expected)
open import CA24I.Controls using (twice-served ; all-made)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList)

shown-page : List (List Bool) → String
shown-page []         = ""
shown-page (bs ∷ bss) = shown-bits bs & shown-page bss

shown-reply : Reply (List Bool) → String
shown-reply (these bss)       = shown-page bss
shown-reply (it-is exhausted) = "exhausted "
shown-reply (it-is cut)       = "cut "

shown-replies : List (Reply (List Bool)) → String
shown-replies []       = "\n"
shown-replies (r ∷ rs) = shown-reply r & "| " & shown-replies rs

against : Outcome (List Bool) → List Request → String
against o rs = shown-replies (expected (answers o) (status o) rs)

asked : Char → Nat → Query → List Request → String
asked 'n' f (query δ p) rs = shown-replies (served f δ p rs)
asked 'o' f (query δ p) rs = against (from-store f δ p) rs
asked 's' f (query δ p) rs = against (search f δ (tree p)) rs
asked 'r' f (query δ p) rs = shown-replies (twice-served f δ p rs)
asked 'e' f (query δ p) rs = shown-replies (all-made f δ p rs)
asked _   f _           rs = bad

-- All numbers of a line. No line has more numbers than characters.
all-numbers : List Char → List Char → Maybe (List Nat)
all-numbers _        []         = just []
all-numbers (_ ∷ ds) (' ' ∷ cs) = with-first (number cs)
  where
  put : Nat → Maybe (List Nat) → Maybe (List Nat)
  put n nothing   = nothing
  put n (just ns) = just (n ∷ ns)
  with-first : Maybe (Nat × List Char) → Maybe (List Nat)
  with-first nothing         = nothing
  with-first (just (n , cs)) = put n (all-numbers ds cs)
all-numbers _        _          = nothing

schedule : List Nat → List Request
schedule []           = []
schedule (zero ∷ ns)  = the-status ∷ schedule ns
schedule (suc q ∷ ns) = a-page q ∷ schedule ns

respond : Char → Char → Maybe (List Nat) → String
respond q w (just (n ∷ m ∷ f ∷ ns)) = by (query-of q n m)
  where
  by : Maybe Query → String
  by nothing  = bad
  by (just p) = asked w f p (schedule ns)
respond _ _ _ = bad

program : String → String
program input = each-line (lines (primStringToList input))
  where
  each-line : List (List Char) → String
  each-line []                  = ""
  each-line ([] ∷ ls)           = each-line ls
  each-line ((q ∷ w ∷ cs) ∷ ls) = respond q w (all-numbers cs cs) & each-line ls
  each-line (_ ∷ ls)            = bad & each-line ls
