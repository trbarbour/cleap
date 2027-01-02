{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38B, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its input. The
-- verified core doesn't import it. A line is as in CA37Q.Program, which answers all ways but three:
--   g  the route of this step, with both guards      e  this step's caller with the ordinary search
--   f  this step's caller with the solver for the target
module CA38B.Program where

open import Kics.Base
open import Asking using (_&_)
open import CA12D.Program using (numbers; lines)
open import CA28O.Program using (bad)
open import CA28O.Way using (all-on)
open import CA35B.Language
open import CA36B.Guard using (target-only)
open import CA36Q.Program using (statement)
open import CA37A.Select using (Route; no-route)
open import CA37Q.Caller using (ordinary; solving)
open import CA37Q.Program using (shown; found-text; answers-text) renaming (line to earlier-line)
open import CA37Q.Wide using (wide)
open import CA38B.Caller
open import CA38B.Fast
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

two-text : Maybe Two → String
two-text (just (two u v u′ v′ l)) = "two " & (primShowNat u & (" " & (primShowNat v & (" " & (primShowNat u′ & (" " & (primShowNat v′ & answers-text l)))))))
two-text nothing                  = "none\n"

route-text : Request → Nat → Route → String
route-text r b no-route = two-text (quick-two (meant r) b)
route-text r b q        = found-text q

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
line ('g' ∷ cs) = read (numbers 17 cs []) λ r b t c k m → route-text r b (wide r b)
line ('e' ∷ cs) = read (numbers 17 cs []) λ r b t c k m → shown (ask-by k all-on [] ordinary r b t c m)
line ('f' ∷ cs) = read (numbers 17 cs []) λ r b t c k m → shown (ask-by k all-on [] (solving target-only) r b t c m)
line cs         = earlier-line cs

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []       = ""
  each (l ∷ ls) = line l & each ls
