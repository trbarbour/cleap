{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38K, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its input. The verified core doesn't import it. A request is
-- a letter, a number k, the credit for everything, and then CA36R.Program's numbers, of which only the client's period and the family matter:
--   S     straight                A     after k
--   O     ordinary                J     joined                     C     the chosen one, `straight` or `after 0`
-- The small letters print only both limits and what was spent. The large ones print CA37R.Program's reply: both limits, 1 if something was counted directly and
-- else 0, what five were found to share, the regions, the direct solves, and CA36R's reply, in which each question is named. The newest block is 0.
module CA38K.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA13H.Language using (Var)
open import CA15C.Finite using (size)
open import CA26F.Program using (_&_ ; numbers)
open import CA27F.Union using (Block ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each ; everyone)
open import CA30R.Ledger using (Limits ; from-to)
open import CA30R.Program using (shown)
open import CA30R.Spend using (Question)
open import CA31P.Hints using (Hints)
open import CA32D.Many using (if-gaining)
open import CA34H.Cliques using (names)
open import CA34H.Program using (zeros-of)
open import CA36D.Regions using (regions)
open import CA36F.Batch using (by-frequency)
open import CA36R.Program using (Request ; request ; read-all ; questions)
open import CA37R.Parts using (count ; going)
open import CA37R.Program using (counted-so ; printed ; told)
open import CA38K.First
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList)

private variable
  j n : Nat

-- As CA36R prints a client that nobody goes on from
client-alone : Limits → List (Question n) → List Nat
client-alone k qs = told k (4 ∷ size qs ∷ size qs ∷ questions qs (0 ∷ []))

in-full : Outcome j n → List Nat
in-full {n = n} o@(in-one S) = counted-so {n = n} nothing (names (everyone n) ∷ []) (count (limits-at o) (going S ∷ [])) (client-alone {n} (from-to 0 0) [])
in-full o@(handed qs t c)    = counted-so nothing (regions t) c (client-alone (limits-at o) qs)
in-full (alone qs k)         = told k (0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ client-alone k qs)
in-full (summed c p)         = printed c p

in-short : Outcome j n → List Nat
in-short o = told (limits-at o) (spent o ∷ [])

served : Char → (k credit : Nat) → Request → String
served way k a (request j n as p _ _ _) = by way
  where
  with-hints : Hints n → Family Nat n → Policy → Outcome j n
  with-hints zs ns q = Run.run if-gaining by-frequency as ns zs p q a
  outcome : Policy → Outcome j n
  outcome = with-hints (zeros-of as) (each tuples as)
  option : Outcome j n
  option = by (zeros-of as) (each tuples as)
    where
    by : Hints n → Family Nat n → Outcome j n
    by zs ns = Run.run if-gaining by-frequency as ns zs p (Run.chosen if-gaining by-frequency as ns zs p) a
  by : Char → String
  by 'S' = shown (in-full (outcome straight))
  by 'A' = shown (in-full (outcome (after k)))
  by 'O' = shown (in-full (outcome ordinary))
  by 'J' = shown (in-full (outcome joined))
  by 'C' = shown (in-full option)
  by 'c' = shown (in-short option)
  by 's' = shown (in-short (outcome straight))
  by 'a' = shown (in-short (outcome (after k)))
  by 'o' = shown (in-short (outcome ordinary))
  by 'j' = shown (in-short (outcome joined))
  by _   = "not a request\n"

line : List Char → String
line []       = ""
line (e ∷ cs) = by (numbers (suc (size cs)) cs)
  where
  answered : (k credit : Nat) → Maybe Request → String
  answered k a nothing  = "not a request\n"
  answered k a (just q) = served e k a q
  by : Maybe (List Nat) → String
  by (just (k ∷ a ∷ ns)) = answered k a (read-all ns)
  by _                   = "not a request\n"

program : String → String
program input = every (lines (primStringToList input))
  where
  every : List (List Char) → String
  every []       = ""
  every (l ∷ ls) = line l & every ls
