{-# OPTIONS --safe --cubical-compatible #-}

-- Settled at a cut: only what the fuel pays for was given, so all derivations can't be claimed.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA13C.CutIsNotAll where

open import Kics.Base
open import CA13C.Delivery
open import CA13C.Ghost
open import CA13C.Controls using (early; to-the-cut)

module Early (n : _) = Received n [] early (λ _ d → d) (λ _ _ _ e → e)

accepted : Early.ExactlyOnce 3 (closing 9) {1} (inl (inr (inl refl)))
accepted = Early.exactly-once-all 3 (closing 9) (tt , refl) tt (inl (inr (inl refl)))

refused : Early.ExactlyOnce 2 (closing 9) {1} (inl (inr (inl refl)))
refused = Early.exactly-once-all 2 (closing 9) (tt , refl) tt (inl (inr (inl refl)))
