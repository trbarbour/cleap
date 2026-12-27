{-# OPTIONS --safe --cubical-compatible #-}

-- No place, two choices of fuel, and the end is called complete.
-- expect: UnequalTerms
-- because: cut != exhausted of type Status
module CA27M.CutForgotten where

open import Kics.Base
open import Kics.Runtime
open import CA13A.Stream using (yield ; done)
open import CA27M.Account
open import CA27M.Controls
open import CA27M.Live hiding (refused)

accepted : pairs-in (events true 0 2 [] in-each-other second) ≡ ((9 , 12) ∷ [] , cut)
accepted = refl

refused : pairs-in (events true 0 2 [] in-each-other second) ≡ ((9 , 12) ∷ [] , exhausted)
refused = refl
