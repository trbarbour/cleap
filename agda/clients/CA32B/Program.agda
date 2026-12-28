{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32B, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a way to ask, perhaps some decisions,
-- and six numbers: t, b, c, the charge q, the solver's budget and the fuel.
--
--   d  `Dispatch`      v  the program with the variable charge, by the ordinary search
--
-- There is a digit for each key of x and then of y: 0 is open, 1 takes the number that the
-- question offers, and 2 refuses it.
module CA32B.Program where

open import Kics.Base
open import Kics.Runtime using (Outcome; ID; Decisions)
open import Asking using (_&_)
open import CA12D.Program using (numbers; lines)
open import CA30A.Program using (text; bad)
open import CA31A.Charge using (ask-charged)
open import CA32B.Dispatch
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList)

module _ (t b c q k m : Nat) where

  fresh : Char → String
  fresh 'd' = text (ask-any k t b c q m)
  fresh 'v' = text (ask-charged t b c q m)
  fresh _   = bad

  later : Char → Decisions → String
  later 'd' δ = text (ask-any-after k t b c q m δ)
  later 'v' δ = text (ordinary-after t b c q m δ)
  later _   δ = bad

  read : Char → List Char → List ID → Decisions → String
  read w []         []       δ = later w δ
  read w ('0' ∷ ds) (i ∷ is) δ = read w ds is δ
  read w ('1' ∷ ds) (i ∷ is) δ = read w ds is ((i , false) ∷ δ)
  read w ('2' ∷ ds) (i ∷ is) δ = read w ds is ((i , true) ∷ δ)
  read _ _          _        _ = bad

  asked : Char → List Char → String
  asked w [] = fresh w
  asked w ds = read w ds (keys for-x b ++ keys for-y c) []

-- The numbers arrive with the last one first.
respond : Char → List Char → Maybe (List Nat) → String
respond w ds (just (m ∷ k ∷ q ∷ c ∷ b ∷ t ∷ [])) = asked t b c q k m w ds
respond _ _  _                                   = bad

line : List Char → String
line []       = ""
line (w ∷ cs) = split cs []
  where
  back : List Char → List Char → List Char
  back []       ds = ds
  back (c ∷ cs) ds = back cs (c ∷ ds)
  split : List Char → List Char → String
  split []         ds = bad
  split (' ' ∷ cs) ds = respond w (back ds []) (numbers 6 (' ' ∷ cs) [])
  split (c ∷ cs)   ds = split cs (c ∷ ds)

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []       = ""
  each (l ∷ ls) = line l & each ls
