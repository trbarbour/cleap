{-# OPTIONS --safe --cubical-compatible #-}

-- A program whose steps ran out, offered as one that grants 0. One that grants 0 does.
-- expect: UnequalTerms
-- because: undecided 5 != decided 0 0 5 of type Called
module CA36O.UndecidedAsNone where

open import Kics.Base
open import CA33O.Adaptive using (passed)
open import CA34O.Budgeted using (budget)
open import CA36O.Controls
open import CA36O.Language

grants-none : call (slow 4 0) (budget 9 9 9) 9 (passed page-0) 15 ≡ decided 0 0 5
grants-none = refl

ran-out : call (slow 4 0) (budget 9 9 9) 9 (passed page-0) 14 ≡ decided 0 0 5
ran-out = refl
