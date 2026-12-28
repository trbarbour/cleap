{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31B, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. The requests are CA30Q's, with one way more:
--
--   s   this step's client, which settles from its own report
--   i   CA30Q's indexed policy, which searches again from the start
--   c, a, o, C, A, I and w are as in CA30Q.Program.
module CA31B.Program where

open import Kics.Base
open import Asking using (_&_)
open import CA12D.Program using (lines)
open import CA29Q.Program using (bad)
open import CA30Q.Desk using (Ask)
open import CA30Q.Program using (respond; settled-text; request)
open import CA31B.Desk using (settling-reply)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList)

answer : Char → Ask → String
answer 's' a = settled-text (settling-reply a)
answer w   a = respond w a

program : String → String
program input = each (lines (primStringToList input))
  where
  by : Maybe (Char × Ask) → String
  by (just (w , a)) = answer w a
  by nothing        = bad
  each : List (List Char) → String
  each []        = ""
  each ([] ∷ ls) = each ls
  each (l ∷ ls)  = by (request l) & each ls
