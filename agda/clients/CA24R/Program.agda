{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24R, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   b    CA23F's two bounds, by block
--   e    CA22I's two bounds, by prefix
--   t    the lower number by block and the upper one by prefix
--   w    what both ask by the account of `Both`: starts and rows by block, then by prefix
-- The numbers are those of CA23F's program: fuel, requested keys, decisions and the plan.
module CA24R.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA23F.Interval using (Bounds ; _to_)
open import CA23F.Program using (Request ; request ; whole ; numbers ; _>>=_)
open import CA24R.Both
open import Asking using (_&_)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

bounds-shown : Bounds → String
bounds-shown (a to b) = primShowNat a & " " & primShowNat b & "\n"

works-shown : Work → Work → String
works-shown (a starts b rows) (c starts d rows) = primShowNat a & " " & primShowNat b & " " & primShowNat c & " " & primShowNat d & "\n"

served : Char → Request → String
served 'b' (request f m ws δ p) = bounds-shown (by-block m ws f δ p)
served 'e' (request f m ws δ p) = bounds-shown (by-prefix m ws f δ p)
served 't' (request f m ws δ p) = bounds-shown (together m ws f δ p)
served 'w' (request f m ws δ p) = works-shown (work-by-block f δ p) (work-by-prefix f δ p)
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
