{-# OPTIONS --safe --cubical-compatible #-}

-- The last row under a fuel that cuts the search, offered as the end of the search.
-- expect: UnequalTerms
-- because: CA33O.Adaptive.none-yet != none-ever of type
module CA34O.SearchOver where

open import Kics.Base
open import Kics.Runtime using (cut)
open import CA31O.Controls using (one ; two ; three ; at)
open import CA33O.Adaptive using (none-ever ; insisting)
open import CA33O.Controls using (always-honest ; once)
open import CA34O.Budgeted
open import CA34O.Controls

over : Nat → Set
over fuel = where-it-is (from all-at-once always-honest fuel 0 (budget 9 3 1)) ≡ just none-ever

accepted : over 6
accepted = refl

refused′ : over 5
refused′ = refl
