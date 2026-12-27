{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28G, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a letter and one number n:
--   o    power-of n                     t    the same with two calls, as CA15B had it     n    CA15B's twice^ n
--   c    the tuples of n names, all of them selected, without a condition     d    the same with two calls     m    by CA24K
--   e    the tuples of n + 1 names that are all equal                         f    the same with two calls
--   z    the same with a contradiction
module CA28G.Program where

open import Kics.Base
open import Kics.Bag using (sym ; subst)
open import CA12D.Program using (lines)
open import CA13H.Language using (_≢_)
open import CA14C.Project using (size)
open import CA15B.Count using (twice^)
open import CA13D.Arithmetic using (+-zero)
open import CA21J.Tuples using (Selection)
open import CA23F.Program using (numbers)
open import CA24K.Classes using (most-tuples)
open import CA24K.Controls using (oldest-first ; chain)
open import CA28G.Before
open import CA28G.Once
open import Asking using (_&_)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

-- All names, as names of the caller beside no common bit
all-names : (n : Nat) → Selection (n + 0) n
all-names n = subst (λ w → Selection w n) (sym (+-zero n)) (oldest-first n)

served : Char → Nat → Maybe Nat
served 'o' n = just (power-of n)
served 't' n = just (two-calls^ n)
served 'n' n = just (twice^ n)
served 'c' n = just (most-tuples-once 0 n n (all-names n) [])
served 'm' n = just (most-tuples 0 n n (all-names n) [])
served 'd' n = just (most-tuples-before 0 n n (all-names n) [])
served 'e' n = just (most-tuples-once 0 (suc n) (suc n) (all-names (suc n)) (chain n))
served 'f' n = just (most-tuples-before 0 (suc n) (suc n) (all-names (suc n)) (chain n))
served 'z' n = just (most-tuples-once 0 (suc n) (suc n) (all-names (suc n)) (inl tt ≢ inl tt ∷ chain n))
served _   _ = nothing

line : List Char → String
line []       = ""
line (e ∷ cs) = one (numbers (suc (size cs)) cs)
  where
  shown : Maybe Nat → String
  shown (just n) = primShowNat n & "\n"
  shown nothing  = "not a request\n"
  one : Maybe (List Nat) → String
  one (just (n ∷ [])) = shown (served e n)
  one _               = "not a request\n"

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []       = ""
  each (l ∷ ls) = line l & each ls
