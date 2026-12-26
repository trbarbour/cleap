{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22L, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a query, a way, the evidence,
-- what is asked, and the numbers t, u, b, c, the solver's budget and the fuel, such as
-- `wosq 4 3 4 2 99 6`.
--
--   w  CA19F's `wider`   c  `carried`   d  `weighed-in` (without u and c)   f  `area`, without a package (without u)
--
--   c  CA20F, a test for each skipped subtree     o  one test
--   e  one test, and no report for the verdict where all draws have fuel
--   t  the control: one test, and a report for each part of the result
--   z  the control: the sum's keys have fuel, so the status is `exhausted`
--
--   n  no evidence     a  all draws     s  the sum's keys
--
--   a  the answers     j  the verdict     q  both     r  both, the verdict first     o  the settled outcome
module CA22L.Program where

open import Kics.Base
open import Kics.Runtime using (Outcome; outcome; Status; Tree; exhausted; cut)
open import Search.Programs using (numᴸ)
open import Asking using (_&_)
open import CA12D.Program using (numbers; lines)
open import CA15E.Prune using (at-most; found)
open import CA18B.Hints using (size)
open import CA19F.Package using (Route; hints-for; plain; route; tree)
open import CA19F.Queries using (wider-offer; weighed-offer; area-offer)
open import CA20F.Support
open import CA20F.Judge using (Verdict; it-is; unknown; no-evidence; too-little-fuel)
open import CA20F.Use
open import CA20F.Queries using (carried-offer)
open import CA22L.Judge
open import CA22L.Use
open import CA22L.Controls using (sum-alone)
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

showVerdict : Verdict → String
showVerdict (it-is s)                 = showStatus s
showVerdict (unknown no-evidence)     = "unknown: no evidence"
showVerdict (unknown too-little-fuel) = "unknown: too little fuel"

shown : Char → Pairs × Verdict → String
shown 'a' q = listed (fst q) & "\n"
shown 'j' q = showVerdict (snd q) & "\n"
shown 'q' q = listed (fst q) & " " & showVerdict (snd q) & "\n"
shown 'r' q = showVerdict (snd q) & listed (fst q) & "\n"
shown _   q = bad

settled : Outcome (Nat × Nat) → String
settled (outcome xs s) = showStatus s & listed xs & "\n"

-- Two reports, on purpose
twice : (k m : Nat) → Evidence → Route → Tree (Nat × Nat) → Pairs × Verdict
twice k m v (hints-for t P) T = found (report-on k m t P) , judge-once (priced v P) m (report-on k m t P)
twice k m v plain           T = quick-once k m v plain T

alone : (k m : Nat) → Route → Tree (Nat × Nat) → Pairs × Verdict
alone k m (hints-for t P) T = found (report-on k m t P) , sum-alone m P
alone k m plain           T = quick-once k m the-sum's plain T

asked : Char → Evidence → Char → (k m : Nat) → Route → Tree (Nat × Nat) → String
asked 'c' v 'o' k m r T = settled (whole k m v r T)
asked 'o' v 'o' k m r T = settled (whole-once k m v r T)
asked _   v 'o' k m r T = bad
asked 'c' v d   k m r T = shown d (quick k m v r T)
asked 'o' v d   k m r T = shown d (quick-once k m v r T)
asked 'e' v 'j' k m r T = showVerdict (early k m v r (snd (quick-once k m v r T))) & "\n"
asked 't' v d   k m r T = shown d (twice k m v r T)
asked 'z' v d   k m r T = shown d (alone k m r T)
asked _   v d   k m r T = bad

-- The numbers arrive with the last one first.
respond : (query way evidence demand : Char) → Maybe (List Nat) → String
respond q w v d (just (m ∷ k ∷ c ∷ b ∷ u ∷ t ∷ [])) = by-evidence v
  where
  γ = (((tt , numᴸ t) , numᴸ u) , numᴸ b) , numᴸ c
  δ = (tt , numᴸ b) , numᴸ t
  ε = ((tt , numᴸ t) , numᴸ b) , numᴸ c
  by : Char → Evidence → String
  by 'w' v = asked w v d k m (route wider-offer [] γ) (tree wider-offer [] γ)
  by 'c' v = asked w v d k m (route carried-offer [] γ) (tree carried-offer [] γ)
  by 'd' v = asked w v d k m (route weighed-offer [] δ) (tree weighed-offer [] δ)
  by 'f' v = asked w v d k m (route area-offer [] ε) (tree area-offer [] ε)
  by _   v = bad
  by-evidence : Char → String
  by-evidence 'n' = by q none
  by-evidence 'a' = by q all-draws
  by-evidence 's' = by q the-sum's
  by-evidence _   = bad
respond _ _ _ _ _ = bad

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []                          = ""
  each ([] ∷ ls)                   = each ls
  each ((q ∷ w ∷ v ∷ d ∷ cs) ∷ ls) = respond q w v d (numbers 6 cs []) & each ls
  each (_ ∷ ls)                    = bad & each ls
