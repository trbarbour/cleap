{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38M, EXECUTABLE SUPPORT: the kind of a beginning, as a compiled client. A line of its input is
--
--   k <first> <seen>      the kind: impossible, over, both m or later m. At least one transition must have been seen
--
-- or one of CA37M.Program's, which reads it then.
module CA38M.Program where

open import Kics.Base
open import Asking using (number ; _&_)
open import CA22M.Program using (only ; words)
open import CA35M.Program using (trace-of)
import CA37M.Program as Ends
open import CA38M.Kind
open import Saved.Program using (none)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

shown : Kind → String
shown impossible = "impossible\n"
shown over       = "over\n"
shown (both m)   = "both " & primShowNat m & "\n"
shown (later m)  = "later " & primShowNat m & "\n"

perform : String → List (List Char) → String
perform input (('k' ∷ []) ∷ first ∷ seen ∷ []) = by (only (number first)) (trace-of seen)
  where
  by : Maybe Nat → _ → String
  by (just first) (just (b ∷ bs)) = shown (kind-of first b bs)
  by _            _               = none
perform input _ = Ends.program input

program : String → String
program input = perform input (words (primStringToList input))
