{-# OPTIONS --safe --cubical-compatible #-}

-- Executable support. Retain CA38B's input, formatting and original commands.
module CA39B.Program where

open import Kics.Base
open import Asking using (_&_)
open import CA12D.Program using (numbers; lines)
open import CA28O.Way using (all-on)
open import CA35B.Language using (Request; meant)
open import CA36B.Guard using (target-only)
open import CA37A.Select using (Route; no-route)
open import CA37Q.Caller using (ordinary; solving)
open import CA37Q.Program using (shown; found-text)
open import CA37Q.Wide using (wide)
open import CA38B.Program using (read; two-text) renaming (line to old)
open import CA39B.Caller using (select; ask)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList)

route : Request → Nat → Route → String
route r b no-route = two-text (select (meant r) b)
route r b q = found-text q

line : List Char → String
line ('G' ∷ cs) = read (numbers 17 cs []) λ r b t c k m → route r b (wide r b)
line ('E' ∷ cs) = read (numbers 17 cs []) λ r b t c k m → shown (ask k all-on [] ordinary r b t c m)
line ('F' ∷ cs) = read (numbers 17 cs []) λ r b t c k m → shown (ask k all-on [] (solving target-only) r b t c m)
line cs = old cs

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each [] = ""
  each (l ∷ ls) = line l & each ls
