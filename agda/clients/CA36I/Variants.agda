{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36I, all programs that ca36i/run.py compares, in one. The first line of the input is a
-- letter for the program, and the other lines are requests to it. A process has one program.
module CA36I.Variants where

open import Kics.Base
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primStringFromList)
import CA35I.Program as Before
open import CA36I.Layouts using (sum-first; z-first; bare; named; _in-notation_)
open import CA36I.Envelope
open import CA36I.Program
open import Saved.Driver using (whole-form)

with-policy : Policy → String → String
with-policy P = each-of whole-form (bundle-app P)

chosen : Char → String → String
chosen 'l' = Before.program                      -- the landed client, without an envelope
chosen 'b' = bound-program                       -- the display counts for the print
chosen 'e' = program                             -- an envelope; refuses other layouts and texts without one
chosen 's' = with-policy record { now = z-first in-notation bare ; if-other = refuse-other ; if-untagged = refuse-untagged }      -- z first
chosen 'k' = with-policy record { now = z-first in-notation bare ; if-other = keep-theirs ; if-untagged = refuse-untagged }       -- z first, and goes on in the layout of a text
chosen 'n' = with-policy record { now = z-first in-notation named ; if-other = keep-theirs ; if-untagged = refuse-untagged }
chosen 't' = with-policy record { now = sum-first in-notation named ; if-other = keep-theirs ; if-untagged = taken-as (sum-first in-notation bare) }  -- and answers for old texts
chosen _   = λ _ → "no such program\n"

variants : String → String
variants input = by (primStringToList input)
  where
  by : List Char → String
  by (c ∷ '\n' ∷ rest) = chosen c (primStringFromList rest)
  by _                 = "no program is named\n"
