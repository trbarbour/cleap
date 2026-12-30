{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35H: before the last pair is known the verdict names four blocks, but the certificate that was carried along isn't refused.
-- It still waits for that pair.
-- expect: UnequalTerms
-- because: asks
module CA35H.CrowdedIsNoRefusalYet where

open import Kics.Base
open import CA30R.Spend using (pair)
open import CA33R.Controls using (at-once)
open import CA34H.Cliques using (four)
open import CA32D.Controls using (four-bits)
open import CA35H.Controls
open import CA35H.Observed

accepted : fst (both-say four-bits (at-once 6)) ≡ together (four (inr (inr (inr (inl tt)))) (inr (inr (inl tt))) (inr (inl tt)) (inl tt))
accepted = refl

refused : fst (both-say four-bits (at-once 5)) ≡ together (four (inr (inr (inr (inl tt)))) (inr (inr (inl tt))) (inr (inl tt)) (inl tt))
refused = refl
