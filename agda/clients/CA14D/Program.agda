{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA14D, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its input. The verified core
-- doesn't import it. Requests:
--   r t b c fuel    the two draws and the test
--   d t b c fuel    the direct answer, expanded
--   n t b c fuel    the direct answer as it is, with its count
module CA14D.Program where

open import Kics.Base
open import Asking using (_&_)
open import CA12D.Program using (numbers; print; lines)
open import CA14D.Model using (reference)
open import CA14D.Solver
open import CA14D.Agreement using (direct)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

shape : Answer → String
shape none           = "none"
shape (one y)        = "one " & primShowNat y
shape (span a z)     = "span " & primShowNat a & " " & primShowNat z
shape (ends z)       = "ends " & primShowNat z

-- The numbers arrive with the last one first.
respond : Char → Maybe (List Nat) → String
respond 'r' (just (f ∷ c ∷ b ∷ t ∷ [])) = print (reference t b c f)
respond 'd' (just (f ∷ c ∷ b ∷ t ∷ [])) = print (direct t b c f)
respond 'n' (just (f ∷ c ∷ b ∷ t ∷ [])) = shape (affordable t b c f) & " = " & primShowNat (count (affordable t b c f)) & "\n"
respond _   _                           = "not a request\n"

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []              = ""
  each ([] ∷ ls)       = each ls
  each ((k ∷ cs) ∷ ls) = respond k (numbers 4 cs []) & each ls
