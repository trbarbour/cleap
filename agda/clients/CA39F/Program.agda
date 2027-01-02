{-# OPTIONS --safe --cubical-compatible #-}

-- Private executable support. The fallback argument is demanded only on failure.
module CA39F.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA15C.Finite using (size)
open import CA26F.Program using (_&_ ; numbers)
open import CA27F.Union using (tuples)
open import CA30E.Grow using (each)
open import CA30R.Program using (shown)
open import CA32D.Many using (if-gaining)
open import CA34H.Program using (zeros-of)
open import CA36F.Batch using (by-frequency)
open import CA36R.Program using (Request ; request ; read-all)
open import CA38K.First using (module Run)
open import CA38K.Program using (in-short)
open import CA38H.View using (place-of)
open import CA39F.Select using (select)
open import CA39F.Count using (direct ; run)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList)

served : Char → Nat → Request → List Nat
served mode a (request j n as p _ _ _) = by mode
  where
  hint : List Nat
  hint = by-hint (zeros-of as) (each tuples as)
    where
    by-hint : _ → _ → List Nat
    by-hint zs ns = in-short (Run.run if-gaining by-frequency as ns zs p (Run.chosen if-gaining by-frequency as ns zs p) a)
  route : List Nat
  route with select as
  ... | nothing = 0 ∷ []
  ... | just (i , l , r) = 1 ∷ place-of i ∷ size l ∷ size r ∷ []
  by : Char → List Nat
  by 'T' = route
  by 'H' = hint
  by 'M' = run as a hint
  by 'S' = run as a (direct as a)
  by _ = direct as a

line : List Char → String
line [] = ""
line (e ∷ cs) with numbers (suc (size cs)) cs
... | just (_ ∷ a ∷ ns) with read-all ns
...   | just q = shown (served e a q)
...   | nothing = "not a request\n"
line (e ∷ cs) | _ = "not a request\n"

program : String → String
program input = every (lines (primStringToList input))
  where
  every : List (List Char) → String
  every [] = ""
  every (l ∷ ls) = line l & every ls
