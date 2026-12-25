{-# OPTIONS --safe --cubical-compatible #-}

-- The theorem takes the worth less 2, so it can't be asked about a coin worth 1.
-- expect: UnequalTerms
-- because: request 0 2 1 2 2 ≡ answer 0 2 1 2 2
module CA13D.ScanAtOne where

open import Kics.Base
open import CA13D.Draws using (request)
open import CA13D.General

accepted : request 1 2 1 2 2 ≡ answer 0 2 1 2 2
accepted = general 0 2 1 2 2

refused : request 0 2 1 2 2 ≡ answer 0 2 1 2 2
refused = general 0 2 1 2 2
