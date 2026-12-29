{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33C, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a way to ask, perhaps some decisions,
-- and seven numbers: t, b, c, the charge q, the solver's budget, the fuel and the limit for q.
--
--   o  the sum written out, for any q       l  the same up to the limit, then the ordinary search
--   d  CA32B's dispatch                     v  the program with the product, by the ordinary search
--   s  only the length of the sum
--
-- There is a digit for each key of x and then of y: 0 is open, 1 takes the number that the
-- question offers, and 2 refuses it. Only l looks at the limit.
module CA33C.Program where

open import Kics.Base
open import Kics.Runtime using (Outcome; ID; Decisions)
open import Asking using (_&_)
open import CA12D.Program using (numbers; lines)
open import CA30A.Program using (text; bad)
open import CA31A.Charge using (ask-charged)
open import CA32B.Dispatch
open import CA33C.Written
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

module _ (t b c q k m limit : Nat) where

  fresh : Char → String
  fresh 'o' = text (ask-own k t b c q m)
  fresh 'l' = text (ask-up-to limit k t b c q m)
  fresh 'd' = text (ask-any k t b c q m)
  fresh 'v' = text (ask-charged t b c q m)
  fresh 's' = primShowNat (terms-for q) & "\n"
  fresh _   = bad

  later : Char → Decisions → String
  later 'o' δ = text (ask-own-after k t b c q m δ)
  later 'l' δ = text (ask-up-to-after limit k t b c q m δ)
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
respond w ds (just (l ∷ m ∷ k ∷ q ∷ c ∷ b ∷ t ∷ [])) = asked t b c q k m l w ds
respond _ _  _                                       = bad

line : List Char → String
line []       = ""
line (w ∷ cs) = split cs []
  where
  back : List Char → List Char → List Char
  back []       ds = ds
  back (c ∷ cs) ds = back cs (c ∷ ds)
  split : List Char → List Char → String
  split []         ds = bad
  split (' ' ∷ cs) ds = respond w (back ds []) (numbers 7 (' ' ∷ cs) [])
  split (c ∷ cs)   ds = split cs (c ∷ ds)

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []       = ""
  each (l ∷ ls) = line l & each ls
