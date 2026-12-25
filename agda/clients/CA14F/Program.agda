{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA14F, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its input. The verified core
-- doesn't import it. Requests:
--   l t b c fuel         the labelled reference: its status, and each payment with its label (0 takes the number, 1 goes below)
--   g t b c fuel         the generated program of CA11H
--   s t b c fuel rank    the selection: `beyond`, `dear` with the missing fuel, or `chosen` with charge, payment and label
module CA14F.Program where

open import Kics.Base
open import Kics.Runtime using (outcome; exhausted; cut; Outcome)
open import Asking using (_&_)
open import CA11H.Workload using (tied; result)
open import CA12D.Interval using (Payment)
open import CA12D.Numbers using (_-_)
open import CA12D.Program using (numbers; print; lines)
open import CA14F.Occurrences
open import CA14F.Ranked using (occurrence)
open import CA14F.Rank
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

showLabel : Label → String
showLabel []          = ""
showLabel (false ∷ l) = "0" & showLabel l
showLabel (true ∷ l)  = "1" & showLabel l

showOccurrence : Labelled Payment → String
showOccurrence (l , (x , y)) = "(" & primShowNat x & "," & primShowNat y & "):" & showLabel l

showLabelled : Outcome (Labelled Payment) → String
showLabelled (outcome xs s) = head s & each xs
  where
  head : _ → String
  head exhausted = "exhausted"
  head cut       = "cut"
  each : List (Labelled Payment) → String
  each []       = "\n"
  each (x ∷ xs) = " " & showOccurrence x & each xs

showSelected : {t b c fuel r : Nat} → Selected t b c fuel r → String
showSelected (beyond _)                                = "beyond\n"
showSelected {t} {b} {c} {fuel} {r} (dear _ _)         = "dear " & primShowNat (charged t b c r - (t + fuel)) & "\n"
showSelected {t} {b} {c} {r = r} (chosen _ _)          = "chosen " & primShowNat (charged t b c r) & " " & showOccurrence (occurrence t b c r) & "\n"

arity : Char → Nat
arity 's' = 5
arity _   = 4

-- The numbers arrive with the last one first.
respond : Char → Maybe (List Nat) → String
respond 'l' (just (f ∷ c ∷ b ∷ t ∷ []))     = showLabelled (labelled t b c f)
respond 'g' (just (f ∷ c ∷ b ∷ t ∷ []))     = print (result tied t b c f)
respond 's' (just (r ∷ f ∷ c ∷ b ∷ t ∷ [])) = showSelected (select t b c f r)
respond _   _                               = "not a request\n"

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []              = ""
  each ([] ∷ ls)       = each ls
  each ((k ∷ cs) ∷ ls) = respond k (numbers (arity k) cs []) & each ls
