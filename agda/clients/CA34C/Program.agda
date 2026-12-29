{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34C, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. A request is a way to ask, perhaps some decisions,
-- and seven numbers: t, b, c, the charge q, the solver's budget, the fuel and the cap for q.
--
--   b  the balanced sum, for any q     o  CA33C's sum     v  the product, by the ordinary search
--   l  the balanced sum up to the cap, then the ordinary search
--   m, n  only make the sum, balanced or CA33C's, and count the sums on the way down
--   s, u  make it and visit all its uses
--
-- There is a digit for each key of x and then of y: 0 is open, 1 takes the number that the
-- question offers, and 2 refuses it. Only l looks at the cap.
module CA34C.Program where

open import Kics.Base
open import Kics.Runtime using (Outcome; ID; Decisions)
open import Asking using (_&_)
open import CA12D.Program using (numbers; lines)
open import CA30A.Program using (text; bad)
open import CA31A.Charge using (ask-charged)
open import CA32B.Dispatch
open import CA33C.Written using (ask-own; ask-own-after; long; terms)
open import CA34C.Balanced
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

module _ (t b c q k m cap : Nat) where

  fresh : Char → String
  fresh 'b' = text (ask-balanced k t b c q m)
  fresh 'o' = text (ask-own k t b c q m)
  fresh 'l' = text (ask-capped cap k t b c q m)
  fresh 'v' = text (ask-charged t b c q m)
  fresh 'm' = primShowNat (way-down (long-balanced q)) & "\n"
  fresh 'n' = primShowNat (way-down (long q)) & "\n"
  fresh 's' = primShowNat (terms (long-balanced q)) & "\n"
  fresh 'u' = primShowNat (terms (long q)) & "\n"
  fresh _   = bad

  later : Char → Decisions → String
  later 'b' δ = text (ask-balanced-after k t b c q m δ)
  later 'o' δ = text (ask-own-after k t b c q m δ)
  later 'l' δ = text (ask-capped-after cap k t b c q m δ)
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
