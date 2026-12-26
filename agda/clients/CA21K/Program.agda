{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21K, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a query, a way to ask it, what
-- is asked, and the numbers t, u, b, c, the solver's budget and the fuel, such as
-- `cob 4 0 4 2 99 6`.
--
--   c  `change`     b  `bundle`, whose second draw depends on the first     w  `wider`
--   f  `area`, which has no package and takes the ordinary route
--
--   l  CA19F's `quick`     o  the replacement     t  the control with two reports
--   u  the replacement without the helper `once`
--   n  the complete route: CA19F's settled outcome
--
--   a  the answers     s  the status     b  the answers, then the status     r  the status, then the answers
--   v  their number, their sum, and the status (what is timed)
module CA21K.Program where

open import Kics.Base
open import Kics.Runtime using (Outcome; outcome; Status; Tree; exhausted; cut)
open import Search.Programs using (numᴸ)
open import Asking using (_&_)
open import CA12D.Program using (numbers; lines)
open import CA15E.Prune using (Told; it-is; not-known)
open import CA19F.Package using (Route; route; tree; quick; whole)
open import CA19F.Queries using (change-offer; bundle-offer; wider-offer; area-offer)
open import CA21K.Once
open import CA21K.Controls using (quick-twice; quick-bare)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

Result : Set
Result = List (Nat × Nat) × Told

bad : String
bad = "not a request\n"

showTold : Told → String
showTold (it-is exhausted) = "exhausted"
showTold (it-is cut)       = "cut"
showTold not-known         = "not-known"

-- On one line
listed : List (Nat × Nat) → String
listed []             = ""
listed ((x , y) ∷ xs) = " (" & primShowNat x & "," & primShowNat y & ")" & listed xs

-- One pass, so that the list isn't kept
sums : (number total : Nat) → List (Nat × Nat) → String
sums n s []             = primShowNat n & " " & primShowNat s
sums n s ((x , y) ∷ xs) = next (suc n) (s + (x + y))
  where
  next : Nat → Nat → String
  next zero    s = ""
  next (suc n) s = sums (suc n) s xs

shown : Char → Result → String
shown 'a' q = listed (fst q) & "\n"
shown 's' q = showTold (snd q) & "\n"
shown 'b' q = listed (fst q) & " " & showTold (snd q) & "\n"
shown 'r' q = showTold (snd q) & listed (fst q) & "\n"
shown 'v' q = sums 0 0 (fst q) & " " & showTold (snd q) & "\n"
shown _   q = bad

settled : Outcome (Nat × Nat) → Result
settled (outcome xs s) = xs , it-is s

asked : Char → Char → (k m : Nat) → Route → Tree (Nat × Nat) → String
asked 'l' d k m r T = shown d (quick k m r T)
asked 'o' d k m r T = shown d (quick-once k m r T)
asked 't' d k m r T = shown d (quick-twice k m r T)
asked 'u' d k m r T = shown d (quick-bare k m r T)
asked 'n' d k m r T = shown d (settled (whole k m r T))
asked _   d k m r T = bad

-- The numbers arrive with the last one first.
respond : Char → Char → Char → Maybe (List Nat) → String
respond q e d (just (m ∷ k ∷ c ∷ b ∷ u ∷ t ∷ [])) = by q
  where
  by : Char → String
  by 'c' = let γ = ((tt , numᴸ t) , numᴸ b) , numᴸ c in asked e d k m (route change-offer [] γ) (tree change-offer [] γ)
  by 'b' = let γ = ((tt , numᴸ b) , numᴸ t) , numᴸ c in asked e d k m (route bundle-offer [] γ) (tree bundle-offer [] γ)
  by 'w' = let γ = (((tt , numᴸ t) , numᴸ u) , numᴸ b) , numᴸ c in asked e d k m (route wider-offer [] γ) (tree wider-offer [] γ)
  by 'f' = let γ = ((tt , numᴸ t) , numᴸ b) , numᴸ c in asked e d k m (route area-offer [] γ) (tree area-offer [] γ)
  by _   = bad
respond _ _ _ _ = bad

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []                      = ""
  each ([] ∷ ls)               = each ls
  each ((q ∷ e ∷ d ∷ cs) ∷ ls) = respond q e d (numbers 6 cs []) & each ls
  each (_ ∷ ls)                = bad & each ls
