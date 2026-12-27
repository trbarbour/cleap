{-# OPTIONS --safe --cubical-compatible #-}

-- A second part that begins with the whole plan again. It pays for the first splits twice.
-- expect: UnequalTerms
-- because: 4 != 7 of type Nat
module CA29J.StateForgotten where

open import Kics.Base
open import CA20C.Controls using (xyz)
open import CA23F.Interval using (least)
open import CA28F.Controls using (deep)
open import CA28F.Inspect using (leftmost)
open import CA29J.Ask
open import CA29J.Controls

accepted : least (Shown.bounds (show (go-on 3 xyz leftmost 7 1 first-two))) ≡ least (Shown.bounds (at-least 7 3 deep))
accepted = refl

refused : least (Shown.bounds from-the-start) ≡ least (Shown.bounds (at-least 7 3 deep))
refused = refl
