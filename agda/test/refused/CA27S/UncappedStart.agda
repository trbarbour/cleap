{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27S: CA26S puts the start of an empty middle behind the line if the price falls. A
-- growth from there would send points that don't exist.
-- expect: UnequalTerms
-- because: 15 != 1
module CA27S.UncappedStart where

open import Kics.Base
open import CA26S.Line using (prepare)
open import CA27S.State

accepted : grown (middle (holding 12 12 0 (prepare 2 1 24 12 12))) (middle (holding 12 12 15 (prepare 2 1 24 12 12))) ≡ growth (span 3 1) (span 4 0)
accepted = refl

wrong : count (before (grown (span 18 0) (span 3 1))) ≡ 1
wrong = refl
