{-# OPTIONS --safe --cubical-compatible #-}

-- The claim that solves are free if limits were known before
-- expect: UnequalTerms
-- because: 4 != 0
module CA38G.KnownIsFree where

open import Kics.Base
open import CA37G.Controls using (Shown ; shown-by)
open import CA37G.Packed using (started ; turns)
open import CA38G.Controls using (early)

accepted : Shown.solves (shown-by (turns (4 ∷ []) (started 2 3 early))) ≡ 4
accepted = refl

refused-one : Shown.solves (shown-by (turns (4 ∷ []) (started 2 3 early))) ≡ 0
refused-one = refl
