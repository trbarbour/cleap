{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25D, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   d    the two bounds counted from the store, the status, and how often the solver starts
--   l    CA23F's two bounds. With fuel for all draws they are the length of a list of rows
--   x    wrong on purpose: a contradiction counts one solution
-- The numbers are those of CA23F's program: fuel, requested keys, decisions and the plan.
module CA25D.Program where

open import Kics.Base
open import Agda.Builtin.Nat using (_*_)
open import CA12D.Program using (lines)
open import CA19B.Plan using (Plan ; block ; split)
open import CA21E.Fates using (two^)
open import CA23F.Interval using (Bounds ; _to_ ; Report ; report ; per-row) renaming (interval to asking)
open import CA23F.Program using (Request ; request ; whole ; numbers ; status-shown ; _>>=_)
open import CA25D.Direct
open import Asking using (_&_)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

bounds-shown : Bounds → String
bounds-shown (a to b) = primShowNat a & " " & primShowNat b

report-shown : Report → Nat → String
report-shown (report b s) k = bounds-shown b & " " & status-shown s & " " & primShowNat k & "\n"

confused : Maybe Nat → Nat
confused nothing  = 1
confused (just k) = two^ k

served : Char → Request → String
served 'd' (request f m ws δ p)                 = report-shown (reported m ws f δ p) (starts f δ p)
served 'l' (request f m ws δ p)                 = bounds-shown (asking m ws f δ p) & "\n"
served 'x' (request f m ws δ (block n ks gs g)) = primShowNat (confused (classes n δ ks gs) * per-row m ws n δ ks) & "\n"
served 'x' (request f m ws δ (split _ _ _))     = "a split\n"
served _   _                                    = "not a request\n"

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
