{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35M, the credit of pages with an answer quota as a compiled client. A line of its input is
--
--   s <number> <trace> <answers> <transitions> ...     the lengths at which these pages stop along the trace, a
--                                                      word of 0 and 1 behind a t, the credit for them from this
--                                                      number on, and the credit that is enough for any trace
--   o <transitions> <first> <number> <opening>         the trace of the opening's query from this number on
--
-- and otherwise one of CA34M.Program, whose `d` has pages that are given. No proof is imported.
module CA35M.Program where

open import Kics.Base
open import Asking using (number; _&_)
open import CA11J.Rounds using (Request; _answers-within_; by-rounds)
open import CA20I.Counting using (Reply; reply; more-counted)
open import CA22M.Program using (only; words)
open import CA25I.Desk using (Command; open-text)
open import CA25I.Program using (commands)
import CA34M.Program as Before
open Before using (all-numbers)
open import CA35M.Traces
open import Saved.Coins
open import Saved.Header using (as-stored)
open import Saved.Opening using (Queries)
open import Saved.Program using (none)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

with-entry : Bool → Maybe Trace → Maybe Trace
with-entry b (just bs) = just (b ∷ bs)
with-entry b nothing   = nothing

trace-of : List Char → Maybe Trace
trace-of ('t' ∷ cs) = by cs
  where
  by : List Char → Maybe Trace
  by []         = just []
  by ('0' ∷ cs) = with-entry false (by cs)
  by ('1' ∷ cs) = with-entry true (by cs)
  by _          = nothing
trace-of _ = nothing

requests : List Nat → Maybe (List Request)
requests []           = just []
requests (_ ∷ [])     = nothing
requests (k ∷ n ∷ ns) = on (requests ns)
  where
  on : Maybe (List Request) → Maybe (List Request)
  on (just rs) = just ((k answers-within n) ∷ rs)
  on nothing   = nothing

needed : Maybe Nat → Maybe Trace → Maybe (List Nat) → String
needed (just T) (just bs) (just ns) = by (requests ns)
  where
  lengths : List Nat → String
  lengths []       = ""
  lengths (n ∷ ns) = primShowNat n & " " & lengths ns
  by : Maybe (List Request) → String
  by (just rs) = lengths (stops bs rs) & "| " & primShowNat (replay-for T bs rs) & " " & primShowNat (replay-any T rs) & "\n"
  by nothing   = none
needed _ _ _ = none

written : Trace → String
written []           = "\n"
written (true ∷ bs)  = "1" & written bs
written (false ∷ bs) = "0" & written bs

observed : Maybe Nat → Maybe Nat → Maybe Nat → Maybe (List (Command coins)) → String
observed (just m) (just first) (just T) (just (open-text _ as-stored q _ _ ∷ [])) = by (more-counted (T answers-within T) (by-rounds first (Queries.tree coins q)))
  where
  by : Reply (Queries.Answer coins) → String
  by (reply _ s _) = written (recorded m s)
observed _ _ _ _ = none

perform : List (List Char) → String
perform (('s' ∷ []) ∷ T ∷ bs ∷ ws)        = needed (only (number T)) (trace-of bs) (all-numbers ws)
perform (('o' ∷ []) ∷ m ∷ first ∷ T ∷ ws) = observed (only (number m)) (only (number first)) (only (number T)) (commands ws)
perform ws                                = Before.perform ws

program : String → String
program input = perform (words (primStringToList input))
