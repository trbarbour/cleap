{-# OPTIONS --safe --cubical-compatible #-}

-- Two choices of fuel, too little of both accounts, and the end is called complete.
-- expect: UnequalTerms
-- because: cut != exhausted of type Status
module CA29M.CutForgotten where

open import Kics.Base
open import Kics.Runtime
open import CA13A.Stream using (yield ; done)
open import CA27M.Controls using (in-each-other ; second)
open import CA29M.Controls
open import CA29M.Scoped
open import CA29M.Tally

accepted : pairs-in (events true 0 1 2 [] in-each-other second) ≡ ((9 , 12) ∷ [] , cut)
accepted = refl

refused : pairs-in (events true 0 1 2 [] in-each-other second) ≡ ((9 , 12) ∷ [] , exhausted)
refused = refl
