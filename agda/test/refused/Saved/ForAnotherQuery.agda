{-# OPTIONS --safe --cubical-compatible #-}

-- A running search, stored as that of another query.
-- expect: UnequalTerms
-- because: the-deep !=< the-twin of type Saved.Controls.Small
module Saved.ForAnotherQuery where

open import Kics.Base
open import CA11J.RoundsStores using (list)
open import CA22B.Text using (Symbol)
open import Saved.Opening hiding (refused)
open import Saved.Controls using (small; the-deep; the-twin)

running : Running small the-deep
running = from-the-start small the-deep 1 list

accepted : Maybe (List Symbol)
accepted = text-of small {q = the-deep} running

refused : Maybe (List Symbol)
refused = text-of small {q = the-twin} running
