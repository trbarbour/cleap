{-# OPTIONS --safe --cubical-compatible #-}

-- Two open prefixes, and one unpaid block.
-- expect: UnequalTerms
-- because: 2 != 1 of type Nat
module CA21H.OnePerBlock where

open import Kics.Base
open import Kics.Bag using (each)
open import Kics.Runtime
open import CA18D.Word using (length)
open import CA19B.Plan using (tree)
open import CA19B.Words using (stopped)
open import CA21H.Refine
open import CA21H.Controls

accepted : halts (rich 0 [] (tree three-draws)) ≡ length (stopped 0 [] three-draws)
accepted = refl

refused : halts (rich 1 [] (tree three-draws)) ≡ length (stopped 1 [] three-draws)
refused = refl
