{-# OPTIONS --safe --cubical-compatible #-}

-- A page that is asked for after the end, with one unit less than it needs. It would make nothing, and is
-- declined all the same. With that unit it comes.
-- expect: UnequalTerms
-- because: CA24A.Declining.Seen.declined 18 17 !=
module CA34M.AfterTheEnd where

open import Kics.Base
open import Kics.Runtime using (cut; exhausted)
open import CA11J.RoundsStores using (list)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA27I.Controls using (wide)
open import CA29K.Room using (Line)
open import CA33M.Planning using (pages-for)
open import CA33M.Controls

all-four : List (Line wide)
all-four = begun (makes-to 4 [] 12 cut ∷ makes-to 4 (1 ∷ []) 16 cut ∷ makes-to 2 (11 ∷ []) 18 exhausted ∷ makes-to 0 [] 18 exhausted ∷ [])

opaque
  unfolding more-counted more-countedᶜ from-list

  enough : at-desk list (with-pages 26 4) (pages-for (4 ∷ 4 ∷ 4 ∷ 4 ∷ [])) ≡ all-four
  enough = refl

  one-unit-less : at-desk list (with-pages 25 4) (pages-for (4 ∷ 4 ∷ 4 ∷ 4 ∷ [])) ≡ all-four
  one-unit-less = refl
