{-# OPTIONS --safe --cubical-compatible #-}

-- Settled at a cut: the answer that costs 3 was not given with fuel 2.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA16B.CutIsNotAll where

open import Kics.Base
open import CA13C.Controls using (early)
open import CA13C.Delivery using (closing)
open import CA16B.Once

module Early (n : _) = Received n early (λ _ d → d) (λ _ _ _ e → e)

accepted : Early.ExactlyOnce 3 (closing 9) {1} (inl (inr (inl refl)))
accepted = Early.exactly-once-all 3 (closing 9) (tt , refl) tt (inl (inr (inl refl)))

refused : Early.ExactlyOnce 2 (closing 9) {1} (inl (inr (inl refl)))
refused = Early.exactly-once-all 2 (closing 9) (tt , refl) tt (inl (inr (inl refl)))
