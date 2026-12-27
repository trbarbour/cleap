{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27A, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is `l t a k m`: the query is CA25A's
-- `late t l a`, with the solver's budget `k` and the fuel `m`.
--
-- The reply has five fields: what CA19F tells; what CA20F says with the evidence of all
-- draws, with the sum's, and with none; the settled outcome, or a complaint if the clients
-- differ; and for either list the nodes, the constraints and the skipped subtrees of its
-- report. c is cut, e exhausted, u unknown for too little fuel, n for no evidence.
module CA27A.Program where

open import Kics.Base
open import Kics.Runtime using (Outcome; outcome; Status; exhausted; cut)
open import Search.Programs using (numᴸ)
open import Asking using (_&_)
open import CA12D.Program using (numbers; lines)
open import CA15E.Prune using (Report; Told; not-known; visits; looked; skipped) renaming (it-is to told-is)
open import CA19F.Package using (Route; hints-for; plain; route)
import CA19F.Package as Draws
open import CA20F.Judge using (Verdict; it-is; unknown; no-evidence; too-little-fuel)
open import CA20F.Use using (Evidence; none; all-draws; the-sum's)
import CA20F.Use as Short
open import CA25A.Controls using (given)
open import CA25A.Queries using (late-offer)
open import CA25A.Twins using (count-of)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat; primStringEquality)

letter : Status → String
letter exhausted = "e"
letter cut       = "c"

told : Told → String
told (told-is s) = letter s
told not-known   = "u"

verdict : Verdict → String
verdict (it-is s)                 = letter s
verdict (unknown no-evidence)     = "n"
verdict (unknown too-little-fuel) = "u"

settled-text : Outcome (Nat × Nat) → String
settled-text (outcome xs s) = letter s & listed xs
  where
  listed : List (Nat × Nat) → String
  listed []             = ""
  listed ((x , y) ∷ xs) = "(" & primShowNat x & "," & primShowNat y & ")" & listed xs

agreed : String → String → String
agreed s t = by (primStringEquality s t)
  where
  by : Bool → String
  by true  = s
  by false = s & "/=" & t

works : Nat → Nat → Route → String
works k m (hints-for t P) = row (Draws.report-at k m t P) & " " & row (Short.report-on k m t P)
  where
  row : {n : Nat} → Report n (Nat × Nat) → String
  row R = primShowNat (visits R) & "," & primShowNat (looked R) & "," & primShowNat (count-of (skipped R))
works k m plain           = "- -"

reply : (l t a k m : Nat) → String
reply l t a k m = told (snd (Draws.ask-quick k m late-offer [] γ)) & " "
    & short all-draws & short the-sum's & short none & " "
    & agreed (settled-text (Draws.ask k m late-offer [] γ)) (settled-text (Short.ask k m all-draws late-offer [] γ)) & " "
    & works k m (route late-offer [] γ) & "\n"
  where
  γ = given t l a
  short : Evidence → String
  short v = verdict (snd (Short.ask-quick k m v late-offer [] γ))

-- The numbers arrive with the last one first.
respond : List Char → String
respond cs = by (numbers 5 (' ' ∷ cs) [])
  where
  by : Maybe (List Nat) → String
  by (just (m ∷ k ∷ a ∷ t ∷ l ∷ [])) = reply l t a k m
  by _ = "not a request\n"

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []        = ""
  each ([] ∷ ls) = each ls
  each (l ∷ ls)  = respond l & each ls
