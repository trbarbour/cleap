{-# OPTIONS --safe --cubical-compatible #-}

-- A reader of origins that exchanges those of two equal answers on the page after a replay.
-- All values and the statuses are the same. The theorem's proof is refused for it.
-- expect: UnequalTerms
-- because: m != Kics.Bag._≅_.to swap m
module CA20K.ExchangedLabels where

open import CA11J.Controls using (draws)
open import CA11J.RoundsStores using (compressed)
open import CA19I.Stores
open import CA20K.Controls
open import CA20K.Stores using (replay)

accepted : Right honest
accepted = certified₂ compressed draws 0 (replay draws 0 (of 2)) (of 5)

refused : Right exchanged-labels
refused = certified₂ compressed draws 0 (replay draws 0 (of 2)) (of 5)
