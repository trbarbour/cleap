{-# OPTIONS --safe --cubical-compatible #-}

-- The number of transitions alone, opened as if it were a place.
-- expect: UnequalTerms
-- because: Nat !=< (List CA22B.Text.Symbol)
module Saved.BareNumber where

open import Kics.Base
open import CA11J.RoundsStores using (list)
open import Saved.Header using (save; as-stored)
open import Saved.Opening hiding (refused)
open import Saved.Controls using (small; the-deep; mine)

accepted : Opened small the-deep
accepted = open-text small 60 as-stored the-deep list (save mine 1 3)

number : Nat
number = 3

refused : Opened small the-deep
refused = open-text small 60 as-stored the-deep list number
