{-# OPTIONS --safe --cubical-compatible #-}

-- Two equal answers of one round, exchanged. Their values can't tell, their words can.
-- expect: UnequalTerms
-- because: false != true
module CA17A.Exchanged where

open import Kics.Base
open import Kics.Runtime
open import CA14G.Demand using (opening; given)
open import CA17A.Controls using (pairs; module Reversed)
open import CA17A.Words using (chunks; marked; marked-chunks)

-- Accepted, of the values.
accepted : given (chunks [] pairs 1 ((3 , 100) ∷ [])) ≡ Reversed.runʳ 8 (opening 1 0 [] pairs)
accepted = refl

refused : given (marked-chunks [] pairs 1 ((3 , 100) ∷ [])) ≡ Reversed.runʳ 8 (opening 1 0 [] (marked pairs))
refused = refl
