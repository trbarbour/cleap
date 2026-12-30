{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36M, the credit from a known beginning as a compiled client. A line of its input is
--
--   b <number> <entries> <answers> <transitions> ...         where these pages stop at the latest if the trace from
--   b <number> <entries> e <end> <answers> <transitions> ... this number on begins with these entries, a word of 0
--                                                            and 1 behind a t, and the credit; with an e, the search
--                                                            ends so many transitions after the number
--
-- and otherwise one of CA35M.Program, whose `o` records entries and whose `d` is the desk. No proof is imported.
module CA36M.Program where

open import Kics.Base
open import Asking using (number ; _&_)
open import CA11J.Rounds using (Request)
open import CA22M.Program using (only ; words)
import CA34M.Program as Numbers
import CA35M.Program as Before
open Before using (trace-of ; requests)
open import CA35M.Traces using (Trace)
open import CA36M.Partial
open import Saved.Program using (none)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

lengths : List Nat → String
lengths []       = ""
lengths (n ∷ ns) = primShowNat n & " " & lengths ns

-- As `reserve`, with the lengths
answer : Nat → List Request → Maybe Known → String
answer T rs (just K) = lengths (planned K rs) & "| " & primShowNat (replay-known T K rs) & "\n"
answer T rs nothing  = "no such end\n"

needed : Maybe Nat → Maybe Trace → (end : Maybe Nat) → Maybe (List Nat) → String
needed (just T) (just bs) end (just ns) = by (requests ns)
  where
  by : Maybe (List Request) → String
  by (just rs) = answer T rs (from-end bs end)
  by nothing   = none
needed _ _ _ _ = none

with-end : Maybe Nat → Maybe Trace → Maybe Nat → Maybe (List Nat) → String
with-end T bs (just e) ns = needed T bs (just e) ns
with-end T bs nothing  ns = none

perform : List (List Char) → String
perform (('b' ∷ []) ∷ T ∷ bs ∷ ('e' ∷ []) ∷ e ∷ ws) = with-end (only (number T)) (trace-of bs) (only (number e)) (Numbers.all-numbers ws)
perform (('b' ∷ []) ∷ T ∷ bs ∷ ws)                  = needed (only (number T)) (trace-of bs) nothing (Numbers.all-numbers ws)
perform ws                                          = Before.perform ws

program : String → String
program input = perform (words (primStringToList input))
