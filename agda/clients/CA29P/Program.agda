{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29P, EXECUTABLE SUPPORT: what is printed for one line of the input. A line is
-- `<engine><rows> <t> <b> <c> <k>`: which comparison, which rows it is given, the target, the
-- bounds, and the number of a row.
--
--   engine  o  CA27L's `recognise`, which counts down
--           f  the replacement, with the builtin
--           d  the same with CA28T's two tests
--           r  no comparison: the rows are only counted. A client that makes them itself
--              does no more.
--   rows    w  the whole line      e  the pairs with a 0
--           b  the whole line, with 1 more for y in row number k
--           s  without row number k      x  with row number k twice
module CA29P.Program where

open import Kics.Base
open import Asking using (_&_)
open import CA12D.Program using (numbers)
open import CA13D.General using (size)
open import CA24H.Even using (Paid; none; ends; whole; pairs; zeros)
open import CA27L.Insert using (recognise)
open import CA28T.Accept using (equal)
open import CA29P.Recognise
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

module Double = With equal

-- Something else in place of one row
at-row : ((Nat × Nat) → List (Nat × Nat)) → Nat → List (Nat × Nat) → List (Nat × Nat)
at-row f k       []       = []
at-row f zero    (v ∷ vs) = f v ++ vs
at-row f (suc k) (v ∷ vs) = v ∷ at-row f k vs

given : Char → (t b c k : Nat) → List (Nat × Nat)
given 'e' t b c k = zeros t b c
given 'b' t b c k = at-row (λ { (x , y) → (x , suc y) ∷ [] }) k (pairs t b c)
given 's' t b c k = at-row (λ _ → []) k (pairs t b c)
given 'x' t b c k = at-row (λ v → v ∷ v ∷ []) k (pairs t b c)
given _   t b c k = pairs t b c

name : Maybe Paid → String
name nothing      = "unknown\n"
name (just none)  = "none\n"
name (just ends)  = "ends\n"
name (just whole) = "whole\n"

respond : Char → (t b c : Nat) → List (Nat × Nat) → String
respond 'o' t b c vs = name (recognise t b c vs)
respond 'f' t b c vs = name (which t b c vs)
respond 'd' t b c vs = name (Double.which t b c vs)
respond 'r' t b c vs = primShowNat (size vs) & "\n"
respond _   t b c vs = "not a request\n"

-- The numbers arrive with the last one first.
program : String → String
program line = read (primStringToList line)
  where
  asked : Char → Char → Maybe (List Nat) → String
  asked e r (just (k ∷ c ∷ b ∷ t ∷ [])) = respond e t b c (given r t b c k)
  asked _ _ _                           = "not a request\n"
  read : List Char → String
  read (e ∷ r ∷ cs) = asked e r (numbers 4 cs [])
  read _            = "not a request\n"
