{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25E, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   e    the two bounds from the prefixes, the status, and the number of feasible prefixes
--   o    CA22I's two bounds
--   x    wrong on purpose: every stopped prefix counts, whatever the solver says
-- The numbers are those of CA23F's program: fuel, requested keys, decisions and the plan.
module CA25E.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA14C.Program using (map)
open import CA19B.Plan using (tree)
open import CA20C.Ends using (ends)
open import CA22I.Bounds using (checked-interval)
open import CA23F.Interval using (_to_)
open import CA23F.Program using (Request ; request ; whole ; numbers ; status-shown ; halts ; _>>=_)
open import CA25E.Prefixes
open import Asking using (_&_)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

estimate-shown : Estimate → String
estimate-shown (estimate (a to b) h s) = primShowNat a & " " & primShowNat b & " " & status-shown s & " " & primShowNat h & "\n"

pair-shown : Nat × Nat → String
pair-shown (a , b) = primShowNat a & " " & primShowNat b & "\n"

served : Char → Request → String
served 'e' (request f m ws δ p) = estimate-shown (estimated m ws f δ p)
served 'o' (request f m ws δ p) = pair-shown (checked-interval m ws f δ p)
served 'x' (request f m ws δ p) = primShowNat (halts (map snd (ends f δ (tree p)))) & "\n"
served _   _                    = "not a request\n"

line : List Char → String
line []       = ""
line (e ∷ cs) = answer (numbers (suc (length cs)) cs >>= whole)
  where
  length : List Char → Nat
  length []       = 0
  length (_ ∷ cs) = suc (length cs)
  answer : Maybe Request → String
  answer (just r) = served e r
  answer nothing  = "not a request\n"

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []       = ""
  each (l ∷ ls) = line l & each ls
