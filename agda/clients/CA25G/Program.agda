{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25G, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is as in CA24I: one of CA23G's
-- queries, a way, the width n of a block, how many blocks m come before it, the fuel, and a
-- schedule, in which `0` asks for the status and `q + 1` for a page of at most q answers.
--
--   n  CA24I's session: the replies, and then what the last session holds
--   j  the same, but the last session is printed first, and so is made first
--   a  its replies alone     b  its last session alone
--   f  after the first request, the others twice, from the same session
--   k  the marked session: for each request the blocks that are priced, and the last session
module CA25G.Program where

open import Kics.Base
open import Kics.Runtime using (Status ; exhausted ; cut)
open import Asking using (_&_)
open import CA12D.Program using (lines)
open import CA13D.General using (size)
open import CA23G.Program using (Query ; query ; query-of ; bad)
open import CA24I.Session
open import CA24I.Program using (shown-replies ; all-numbers ; schedule)
open import CA25G.Marked
open import CA25G.Client
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

-- The status so far, how many paid blocks wait, and how many have no price
held : Status → Nat → Nat → String
held s k n = told s & " " & primShowNat k & " " & primShowNat n & "\n"
  where
  told : Status → String
  told exhausted = "exhausted"
  told cut       = "cut"

shown-session : Session {List Bool} → String
shown-session (session _ s rs βs) = held s (size rs) (size βs)

shown-marked : Marked {Nat} {List Bool} → String
shown-marked S = shown-session (forget S)

marks : List Nat → String
marks []       = "| "
marks (i ∷ is) = primShowNat i & " " & marks is

both-ways : Char → List (Reply (List Bool)) × Session → String
both-ways 'n' p = shown-replies (fst p) & shown-session (snd p)
both-ways 'j' p = shown-session (snd p) & shown-replies (fst p)
both-ways 'a' p = shown-replies (fst p)
both-ways 'b' p = shown-session (snd p)
both-ways _   p = bad

forked : (List (Reply (List Bool)) × Session) × (List (Reply (List Bool)) × Session) → String
forked p = both-ways 'n' (fst p) & both-ways 'n' (snd p)

noted-run : {f : Nat} {δ : _} → Run {Nat} {List Bool} f δ → String
noted-run (end S)      = "\n" & shown-marked S
noted-run (did is a r) = marks is & noted-run r

asked : Char → Nat → Query → List Request → String
asked 'f' f (query δ p) rs = forked (two-lines f δ rs (open-session p))
asked 'k' f (query δ p) rs = noted-run (run f δ rs (open-marked p))
asked w   f (query δ p) rs = both-ways w (along f δ rs (open-session p))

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
  each-line ((q ∷ w ∷ cs) ∷ ls) = respond q w (all-numbers cs cs) & "=\n" & each-line ls
  each-line (_ ∷ ls)            = bad & "=\n" & each-line ls
