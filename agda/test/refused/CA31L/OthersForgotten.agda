{-# OPTIONS --safe --cubical-compatible #-}

-- A member that cleared grows again, and the entry that the others keep isn't counted: six places are charged in the end, with a budget of five. Counted, there is no room, and three are.
-- expect: UnequalTerms
-- because: 6 != 3 of type Nat
module CA31L.OthersForgotten where

open import Kics.Base
open import CA30K.Pool using (charge ; lookup)
open import CA31L.Common
open import CA31L.Controls using (behind ; parts-ways ; cleared-apart ; forgets-others)

charged : Commons Nat → Nat
charged P = charge (bare (Commons.members P))

accepted : charged (behind parts-ways (none-yet 2 5)) ≡ 3
accepted = refl

refused : charged (forgets-others cleared-apart) ≡ 3
refused = refl
