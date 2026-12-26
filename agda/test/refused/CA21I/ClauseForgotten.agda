{-# OPTIONS --safe --cubical-compatible #-}

-- The number without the clause is right only where the clause says nothing new.
-- expect: UnequalTerms
-- because: 4 != 3 of type Nat
module CA21I.ClauseForgotten where

open import Kics.Base
open import CA18H.Lists using (_*_)
open import CA19D.Controls using (x-is)
open import CA20E.Controls using (key ; key-distinct)
open import CA21I.Count
open import CA21I.Exact
open import CA21I.Controls

accepted : before-clauses 2 1 key key-distinct 1 [] (chosen different) ≡ at-fuel 1 [] (chosen different)
accepted = refl

refused : before-clauses 2 1 key key-distinct 1 [] (chosen y-private) ≡ at-fuel 1 [] (chosen y-private)
refused = refl
