{-# OPTIONS --safe --cubical-compatible #-}

-- The record is read though a key differs that only failures asked for.
-- expect: UnequalTerms
-- because: != [] of type List (Waiting Nat)
module CA19L.FailedQuestion where

open import Kics.Base
open import Kics.Runtime
open import CA14G.Machine
open import CA17A.Words using (marked)
open import CA18E.Rebase hiding (at)
open import CA19L.Record
open import CA19L.Controls
open Keep

accepted : later (serve 9 (keep barren 1 []) ((value₁ , false) ∷ [])) ≡ later (resume 9 (start 1 ((value₁ , false) ∷ []) barren))
accepted = refl

refused : later (restored [] ((value₁ , false) ∷ []) (page (keep barren 1 []))) ≡ later (resume 9 (start 1 ((value₁ , false) ∷ []) barren))
refused = refl
