{-# OPTIONS --safe --cubical-compatible #-}

-- For a tree that isn't known, exhaustion needs its bound: the height, or `need`.
-- expect: UnequalTerms
-- because: ⊤ !=<
module CA10E.OpenFuel where

open import Kics.Base
open import Kics.Runtime
open import CA10E.Fuel

accepted : {A : Set} (t : Tree A) → Exhausted (status (search (need [] t) [] t))
accepted t = enough (need [] t) [] t (≤-refl (need [] t))

refused : {A : Set} (t : Tree A) → Exhausted (status (search 5 [] t))
refused t = tt
