{-# OPTIONS --safe --cubical-compatible #-}

-- A page that is refused once, with one refusal, offered as if all rows came. With two they do.
-- expect: UnequalTerms
-- because: [] != two ∷ three ∷ [] of type List CA31O.Sequence.Row
module CA34O.RefusalSpent where

open import Kics.Base
open import Kics.Runtime using (cut)
open import CA31O.Controls using (one ; two ; three ; at)
open import CA33O.Adaptive using (none-ever ; insisting)
open import CA33O.Controls using (always-honest ; once)
open import CA34O.Budgeted
open import CA34O.Controls

all-rows : Nat → Set
all-rows F = rows (from (blind (insisting 0)) once 5 0 (budget 4 3 F)) ≡ one ∷ two ∷ three ∷ []
  where
  rows : Begun → _
  rows (begun x)     = given x
  rows (not-begun _) = []

accepted : all-rows 2
accepted = refl

refused′ : all-rows 1
refused′ = refl
