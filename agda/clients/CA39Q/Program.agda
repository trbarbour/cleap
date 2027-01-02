{-# OPTIONS --safe --cubical-compatible #-}

-- Executable support for full replies and route inspection.
module CA39Q.Program where

open import Kics.Base
open import Asking using (_&_)
open import CA12D.Program using (numbers; lines)
open import CA28O.Way using (all-on)
open import CA35B.Language using (Request; meant)
open import CA37A.Select using (Route; no-route)
open import CA37Q.Program using (shown; found-text)
open import CA37Q.Wide using (wide)
open import CA38B.Program using (read; two-text)
open import CA38Q.Picked using (by-target; by-length)
import CA38Q.Program as Old
open import CA39Q.Caller using (select; ask; over)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList)

route : Request → Nat → Route → String
route r b no-route = two-text (select (meant r) b)
route r b q = found-text q

flag : Bool → String
flag true = "over\n"
flag false = "fits\n"

line : List Char → String
line ('G' ∷ cs) = read (numbers 17 cs []) λ r b t c k m → route r b (wide r b)
line ('R' ∷ cs) = read (numbers 17 cs []) λ r b t c k m → shown (ask by-target k all-on [] r b t c m)
line ('S' ∷ cs) = read (numbers 17 cs []) λ r b t c k m → shown (ask by-length k all-on [] r b t c m)
line ('T' ∷ cs) = read (numbers 17 cs []) λ r b t c k m → flag (over (meant r) b)
line cs = Old.line cs

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each [] = ""
  each (l ∷ ls) = line l & each ls
