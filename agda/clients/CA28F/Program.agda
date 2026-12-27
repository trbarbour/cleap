{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28F, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   o    the two bounds and the status, opening the leftmost split first; then the blocks that
--        were counted, the splits still closed and the units that found nothing closed
--   w    the same, opening the split first that most rows reach
--   z    CA25D's bounds, status and starts, without the units
--   x    wrong on purpose: the same with the units given to the search
--   e    how many units open everything
-- The numbers: the units, and then those of CA23F's program: fuel, requested keys, decisions, plan.
module CA28F.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA14C.Project using (size)
open import CA23F.Interval using (Report)
open import CA23F.Program using (Request ; request ; whole ; numbers ; one ; status-shown ; _>>=_)
open import CA25D.Direct using (starts) renaming (reported to without)
open import CA25D.Program using (bounds-shown ; report-shown)
open import CA28F.Inspect
open import Asking using (_&_)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

looking : Order → Nat → Request → String
looking o k (request f m ws δ p) = bounds-shown (total xs) & " " & status-shown (Report.state (reported m ws o k f δ p)) & " " & primShowNat (solves xs) & " " & primShowNat (size (widths xs)) & " " & primShowNat rest & "\n"
  where
  seen = looked m ws o k (pieces m ws f δ p)
  xs   = fst seen
  rest = snd seen

served : Char → Nat → Request → String
served 'o' k r                    = looking leftmost k r
served 'w' k r                    = looking widest k r
served 'z' k (request f m ws δ p) = report-shown (without m ws f δ p) (starts f δ p)
served 'x' k (request f m ws δ p) = report-shown (without m ws (k + f) δ p) (starts (k + f) δ p)
served 'e' k (request f m ws δ p) = primShowNat (to-open δ p) & "\n"
served _   _ _                    = "not a request\n"

line : List Char → String
line []       = ""
line (e ∷ cs) = answer (numbers (suc (size cs)) cs >>= λ ns → one ns >>= λ (k , ns) → whole ns >>= λ r → just (k , r))
  where
  answer : Maybe (Nat × Request) → String
  answer (just (k , r)) = served e k r
  answer nothing        = "not a request\n"

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []       = ""
  each (l ∷ ls) = line l & each ls
