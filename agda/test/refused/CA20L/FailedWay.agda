{-# OPTIONS --safe --cubical-compatible #-}

-- The price of a failed way is left out, and the caller isn't told that it was cut.
-- expect: UnequalTerms
-- because: exhausted != cut of type Status
module CA20L.FailedWay where

open import Kics.Base
open import Kics.Runtime
open import CA10F.Workload using (independent ; full ; tree)
open import CA13I.Replay using (traced)
open import CA19L.Query using (first-number ; second-number ; same-first ; same-second)
open import CA20L.Priced
open import CA20L.Product
open import CA20L.Loose
open import CA20L.Controls

accepted : serve 1 (record-of 9 [] fails-late) ≡ search 1 [] fails-late
accepted = refl

refused : serve 1 (answers-only (record-of 9 [] fails-late)) ≡ search 1 [] fails-late
refused = refl
