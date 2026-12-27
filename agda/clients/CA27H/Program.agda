{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27H, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A line is one of CA23G's queries, a way, the
-- width n of a block, how many blocks m come before it, the fuel, and a tree of requests: how
-- many go to the first session, and for each its number (0 the status, q + 1 a page of at most
-- q answers) and how many go to the session behind it, followed by these.
--
--   n  CA24I's sessions: all replies      k  the marked ones: the blocks that are priced
module CA27H.Program where

open import Kics.Base
open import Asking using (_&_)
open import CA12D.Program using (lines)
open import CA13D.General using (size)
open import CA23G.Program using (Query ; query ; query-of ; bad)
open import CA24I.Session
open import CA24I.Program using (shown-replies ; all-numbers)
open import CA25G.Marked
open import CA27H.Forks
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

request : Nat → Request
request zero    = the-status
request (suc q) = a-page q

-- A tree and the numbers behind it. The first argument is more than there are numbers.
forks : (more : Nat) (how-many : Nat) → List Nat → Maybe (Forks × List Nat)
forks zero    _       _            = nothing
forks (suc k) zero    ns           = just (none , ns)
forks (suc k) (suc n) (r ∷ m ∷ ns) = below (forks k m ns)
  where
  rest : Forks → Maybe (Forks × List Nat) → Maybe (Forks × List Nat)
  rest fs nothing          = nothing
  rest fs (just (gs , ms)) = just (ask (request r) fs gs , ms)
  below : Maybe (Forks × List Nat) → Maybe (Forks × List Nat)
  below nothing          = nothing
  below (just (fs , ms)) = rest fs (forks k n ms)
forks (suc k) (suc n) _            = nothing

marks : List Nat → String
marks []       = "\n"
marks (i ∷ is) = primShowNat i & " " & marks is

asked : Char → Nat → Query → Forks → String
asked 'n' f (query δ p) fs = shown-replies (tree-replies f δ fs (open-session p))
asked 'k' f (query δ p) fs = marks (charges f δ fs (open-marked p))
asked _   f _           fs = bad

respond : Char → Char → Maybe (List Nat) → String
respond q w (just (n ∷ m ∷ f ∷ c ∷ ns)) = by (query-of q n m) (forks (suc (suc (size ns))) c ns)
  where
  by : Maybe Query → Maybe (Forks × List Nat) → String
  by (just p) (just (fs , [])) = asked w f p fs
  by _        _                = bad
respond _ _ _ = bad

program : String → String
program input = each-line (lines (primStringToList input))
  where
  each-line : List (List Char) → String
  each-line []                  = ""
  each-line ([] ∷ ls)           = each-line ls
  each-line ((q ∷ w ∷ cs) ∷ ls) = respond q w (all-numbers cs cs) & each-line ls
  each-line (_ ∷ ls)            = bad & each-line ls
