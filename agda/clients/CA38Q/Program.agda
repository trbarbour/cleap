{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38Q, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its input. The verified core doesn't import it. A line is as in
-- CA38B.Program, which answers all ways but three:
--   s  this step's caller, and CA37Q's rule picks the search      r  the same with CA38A's rule      p  only what the two rules pick
module CA38Q.Program where

open import Kics.Base
open import Asking using (_&_)
open import CA12D.Program using (numbers; lines)
open import CA28O.Way using (all-on)
open import CA37Q.Program using (shown)
open import CA38A.Program using (read; picked)
open import CA38B.Program using () renaming (line to earlier-line)
open import CA38Q.Picked
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList)

line : List Char → String
line ('s' ∷ cs) = read (numbers 17 cs []) λ r b t c k m → shown (ask by-length k all-on [] r b t c m)
line ('r' ∷ cs) = read (numbers 17 cs []) λ r b t c k m → shown (ask by-target k all-on [] r b t c m)
line ('p' ∷ cs) = read (numbers 17 cs []) λ r b t c k m → picked (by-length b t c) & (" " & (picked (by-target b t c) & "\n"))
line cs         = earlier-line cs

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []       = ""
  each (l ∷ ls) = line l & each ls
