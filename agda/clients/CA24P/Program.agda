{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24P, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a query, a client, what is
-- asked, and the numbers t, u, b, c, the solver's budget and the fuel, such as
-- `wsq 4 3 4 2 99 6`.
--
--   w  CA19F's `wider`   c  `carried`   d  `weighed-in` (without u and c)   f  `area`, without a package (without u)
--
--   f  CA19F as it landed     k  the copy with the same keys
--   n a s  the copy with the shorter list, and no evidence, all draws, or the sum's keys
--
--   a  the answers     j  what is told of the status     q  both     o  the settled outcome
--   g  both, and then the outcome's status, by a second question, if nothing is told
--   e  the answers and the verdict with its reason     v  the verdict alone     (both for the copy only)
--   r  the search without a package
module CA24P.Program where

open import Kics.Base
open import Kics.Runtime using (Outcome; outcome; status; Status; Tree; exhausted; cut; search)
open import Search.Programs using (numᴸ)
open import Asking using (_&_)
open import CA12D.Program using (numbers; lines)
open import CA15E.Prune using (Told; not-known) renaming (it-is to told-is)
import CA19F.Package as Landed
open import CA19F.Queries using (wider-offer; weighed-offer; area-offer)
open import CA20F.Judge using (Verdict; it-is; unknown; no-evidence; too-little-fuel)
open import CA20F.Use using (none; all-draws; the-sum's)
open import CA20F.Queries using (carried-offer)
open import CA24P.Package
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

Pairs : Set
Pairs = List (Nat × Nat)

bad : String
bad = "not a request\n"

listed : Pairs → String
listed []             = ""
listed ((x , y) ∷ xs) = " (" & primShowNat x & "," & primShowNat y & ")" & listed xs

showStatus : Status → String
showStatus exhausted = "exhausted"
showStatus cut       = "cut"

showTold : Told → String
showTold (told-is s) = showStatus s
showTold not-known   = "unknown"

showVerdict : Verdict → String
showVerdict (it-is s)                 = showStatus s
showVerdict (unknown no-evidence)     = "unknown: no evidence"
showVerdict (unknown too-little-fuel) = "unknown: too little fuel"

outcome-shown : Outcome (Nat × Nat) → String
outcome-shown (outcome xs s) = showStatus s & listed xs & "\n"

-- The settled status is asked for only if nothing is told.
then-settled : Outcome (Nat × Nat) → Told → String
then-settled o (told-is s) = showStatus s
then-settled o not-known   = "unknown, settled as " & showStatus (status o)

-- A user of CA19F's interface, whoever answers
seen : Char → Pairs × Told → Outcome (Nat × Nat) → String
seen 'a' q o = listed (fst q) & "\n"
seen 'j' q o = showTold (snd q) & "\n"
seen 'q' q o = listed (fst q) & " " & showTold (snd q) & "\n"
seen 'g' q o = listed (fst q) & " " & then-settled o (snd q) & "\n"
seen 'o' q o = outcome-shown o
seen _   q o = bad

explained-shown : Pairs × Verdict → String
explained-shown (xs , w) = listed xs & " " & showVerdict w & "\n"

module _ (k m : Nat) (r : Route) (T : Tree (Nat × Nat)) where

  by-copy : Form → Char → String
  by-copy c 'e' = explained-shown (explained k m c r T)
  by-copy c 'v' = showVerdict (status-of k m c r T) & "\n"
  by-copy c d   = seen d (quick k m c r T) (whole k m c r T)

  asked : (client demand : Char) → String
  asked 'f' 'r' = outcome-shown (search m [] T)
  asked 'f' d   = seen d (Landed.quick k m r T) (Landed.whole k m r T)
  asked 'k' d   = by-copy same-keys d
  asked 'n' d   = by-copy (shorter none) d
  asked 'a' d   = by-copy (shorter all-draws) d
  asked 's' d   = by-copy (shorter the-sum's) d
  asked _   d   = bad

-- The numbers arrive with the last one first.
respond : (query client demand : Char) → Maybe (List Nat) → String
respond q c d (just (m ∷ k ∷ n ∷ b ∷ u ∷ t ∷ [])) = by q
  where
  γ = (((tt , numᴸ t) , numᴸ u) , numᴸ b) , numᴸ n
  δ = (tt , numᴸ b) , numᴸ t
  ε = ((tt , numᴸ t) , numᴸ b) , numᴸ n
  by : Char → String
  by 'w' = asked k m (route wider-offer [] γ) (tree wider-offer [] γ) c d
  by 'c' = asked k m (route carried-offer [] γ) (tree carried-offer [] γ) c d
  by 'd' = asked k m (route weighed-offer [] δ) (tree weighed-offer [] δ) c d
  by 'f' = asked k m (route area-offer [] ε) (tree area-offer [] ε) c d
  by _   = bad
respond _ _ _ _ = bad

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []                      = ""
  each ([] ∷ ls)               = each ls
  each ((q ∷ c ∷ d ∷ cs) ∷ ls) = respond q c d (numbers 6 cs []) & each ls
  each (_ ∷ ls)                = bad & each ls
