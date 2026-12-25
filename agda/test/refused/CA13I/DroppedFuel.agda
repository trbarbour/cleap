{-# OPTIONS --safe --cubical-compatible #-}

-- A cut result kept for fuel 1 is offered for fuel 2.
-- expect: UnequalTerms
-- because: 1 != 2 of type Nat
module CA13I.DroppedFuel where

open import Kics.Base
open import Kics.Runtime
open import CA13I.Keys
open import CA13I.Replay
open import CA13I.Cache
open import CA13I.Controls

accepted : (δ : Decisions) → view (keys small) δ ≡ view (keys small) [] → search 1 [] small ≡ search 1 δ small
accepted δ e = sym (same-search 1 small {δ} {[]} (same-view (keys small) {δ} {[]} e))
  where open import Kics.Bag using (sym)

refused : (δ : Decisions) → view (keys small) δ ≡ view (keys small) [] → search 1 [] small ≡ search 2 δ small
refused δ e = sym (same-search 1 small {δ} {[]} (same-view (keys small) {δ} {[]} e)) where open import Kics.Bag using (sym)
