{-# OPTIONS --safe --cubical-compatible #-}

-- The successful rows come in the table's order, and the condition still fails: y is drawn while x is open.
-- expect: UnequalTerms
-- because: CA20C.Order.first-open 2 xy [] ≡ just CA20C.Controls.y
module CA21F.HiddenByFailure where

open import Kics.Base
open import CA21F.Paid
open import CA21F.Controls

accepted : winners 1 one-side (path-order 1 one-side) ≡ winners 1 one-side (table 1 one-side)
accepted = refl

refused : Paid 2 xy 1 [] one-side
refused = refl , tt , tt
