{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38A, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its input. The
-- verified core doesn't import it. A line is as in CA37Q.Program, which answers all ways but two:
--   n  this step's rule picks the search
--   p  only the pick of both rules: CA37Q's, then this step's
module CA38A.Program where

open import Kics.Base
open import Asking using (_&_)
open import CA12D.Program using (numbers; lines)
open import CA28O.Program using (bad)
open import CA28O.Way using (all-on)
open import CA35B.Language
open import CA36Q.Program using (statement)
open import CA37Q.Caller using (Strategy; ordinary; solving; chosen)
open import CA37Q.Program using (shown) renaming (line to earlier-line)
open import CA38A.Rule
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList)

picked : Strategy → String
picked ordinary    = "ordinary"
picked (solving _) = "solver"

with-request : (Nat × Nat × Nat) → Maybe Request → Maybe Request
with-request _             nothing  = nothing
with-request (s , u , v) (just r) = statement s u v r

read : Maybe (List Nat) → (Request → (b t c k m : Nat) → String) → String
read (just (v₄ ∷ u₄ ∷ s₄ ∷ v₃ ∷ u₃ ∷ s₃ ∷ v₂ ∷ u₂ ∷ s₂ ∷ v₁ ∷ u₁ ∷ s₁ ∷ m ∷ k ∷ c ∷ t ∷ b ∷ [])) f =
  by (with-request (s₁ , u₁ , v₁) (with-request (s₂ , u₂ , v₂) (with-request (s₃ , u₃ , v₃) (statement s₄ u₄ v₄ []))))
  where
  by : Maybe Request → String
  by nothing  = bad
  by (just r) = f r b t c k m
read _ _ = bad

line : List Char → String
line ('n' ∷ cs) = read (numbers 17 cs []) λ r b t c k m → shown (ask-aimed k all-on [] r b t c m)
line ('p' ∷ cs) = read (numbers 17 cs []) λ r b t c k m → picked (chosen c) & (" " & (picked (aimed b t c) & "\n"))
line cs         = earlier-line cs

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []       = ""
  each (l ∷ ls) = line l & each ls
