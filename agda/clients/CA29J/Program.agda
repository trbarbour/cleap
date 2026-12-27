{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29J, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and then numbers:
--   o    the question with j + k units, opening the leftmost split first: yes, no or the two bounds;
--        the units left, the status, the blocks that were counted and the splits still closed
--   w    the same, opening the split first that most rows reach
--   p    as o, in two parts: with j units, and then k more from that reply
--   q    as w, in two parts
--   b    CA28F with all j + k units, and the verdict afterwards
--   x    wrong on purpose: the second part begins with the whole plan again
-- The numbers: the target, j, k, and then those of CA23F's program: fuel, requested keys, decisions, plan.
module CA29J.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA14C.Program using (Keys)
open import CA14C.Project using (size)
open import CA23F.Program using (Request ; request ; whole ; numbers ; one ; status-shown ; _>>=_)
open import CA25D.Program using (bounds-shown)
open import CA28F.Inspect
open import CA29J.Ask
open import Asking using (_&_)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

verdict-shown : Verdict → String
verdict-shown reached     = "yes"
verdict-shown missed      = "no"
verdict-shown (between b) = bounds-shown b

reply-shown : Request → {A : Set} → Reply A → String
reply-shown (request f m ws δ p) r = verdict-shown (says r) & " " & primShowNat (credit r) & " " & status-shown (search-says f δ p) & " " & primShowNat (solves (state r)) & " " & primShowNat (size (widths (state r))) & "\n"

question : Order → Nat → Nat → Request → String
question o t k r@(request f m ws δ p) = reply-shown r (asked m ws o t k f δ p)

in-two : Order → Nat → Nat → Nat → Request → String
in-two o t j k r@(request f m ws δ p) = reply-shown r (go-on m ws o t k (asked m ws o t j f δ p))

-- The pieces are an argument, so that they are made once.
judged : Nat → {A : Set} → List (Piece A) × Nat → Reply A
judged t (xs , k) = reply (verdict t (total xs)) k xs

all-units : Nat → Nat → Request → String
all-units t k r@(request f m ws δ p) = reply-shown r (judged t (looked m ws leftmost k (pieces m ws f δ p)))

again : Nat → Nat → Nat → Request → String
again t j k r@(request f m ws δ p) = question leftmost t (credit (asked m ws leftmost t j f δ p) + k) r

served : Char → Nat → Nat → Nat → Request → String
served 'o' t j k = question leftmost t (j + k)
served 'w' t j k = question widest t (j + k)
served 'p' t j k = in-two leftmost t j k
served 'q' t j k = in-two widest t j k
served 'b' t j k = all-units t (j + k)
served 'x' t j k = again t j k
served _   t j k = λ _ → "not a request\n"

line : List Char → String
line []       = ""
line (e ∷ cs) = answer (numbers (suc (size cs)) cs >>= λ ns → one ns >>= λ (t , ns) → one ns >>= λ (j , ns) → one ns >>= λ (k , ns) → whole ns >>= λ r → just (served e t j k r))
  where
  answer : Maybe String → String
  answer (just s) = s
  answer nothing  = "not a request\n"

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []       = ""
  each (l ∷ ls) = line l & each ls
