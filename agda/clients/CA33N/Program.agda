{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33N, EXECUTABLE SUPPORT: four programs behind one, so that one build runs them all. The
-- verified core doesn't import it. The first line of the input says which one gets the rest:
--   b   CA32N's program as it is
--   n   the same with this step's shelf
--   q   CA32Q's program
--   i   CA32I's program
module CA33N.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA23R.Routes using (tracing)
open import CA29M.Program using (refusal)
open import CA31N.Program using (Name ; named ; same-name ; numbers)
open import CA32N.Shelf using (Limits ; limits)
import CA32N.Program as Shelf-before
import CA32Q.Program as Capped
import CA32I.Program as Saved
import CA33N.Shelf as Now
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primStringFromList)

module Reading (m : Limits) where
  open Shelf-before.Running m using (Step ; Demand ; all-printed)

  run-all : Maybe (List Step × List Demand) → String
  run-all (just (ps , ds)) = all-printed ds (Now.Calls.session {A = Nat} same-name named tracing m ps [])
  run-all nothing          = refusal

shelf-now : List Char → String
shelf-now input = start (lines input)
  where
  with-limits : Maybe (List Nat) → List (List Char) → String
  with-limits (just (most ∷ keys ∷ nodes ∷ [])) ls = Reading.run-all (limits most keys nodes) (Shelf-before.Reading.steps (limits most keys nodes) ls)
  with-limits _                                  ls = refusal
  start : List (List Char) → String
  start (l ∷ ls) = with-limits (numbers 2 l) ls
  start []       = refusal

program : String → String
program input = by (primStringToList input)
  where
  by : List Char → String
  by ('b' ∷ '\n' ∷ cs) = Shelf-before.program (primStringFromList cs)
  by ('n' ∷ '\n' ∷ cs) = shelf-now cs
  by ('q' ∷ '\n' ∷ cs) = Capped.program (primStringFromList cs)
  by ('i' ∷ '\n' ∷ cs) = Saved.program (primStringFromList cs)
  by _                 = "not a request\n"
