{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35H: five members of which any two share something, with all pairs known. Both name four of them, but not the same ones.
-- expect: UnequalTerms
-- because: !=
module CA35H.OtherFourMembers where

open import Kics.Base
open import CA30R.Spend using (pair)
open import CA33R.Controls using (at-once)
open import CA34H.Cliques using (four)
open import CA32D.Controls using (four-bits)
open import CA35H.Controls
open import CA35H.Observed

accepted : fst (both-say four-bits (at-once 6)) ≡ snd (both-say four-bits (at-once 6))
accepted = refl

refused : fst (both-say five (at-once 10)) ≡ snd (both-say five (at-once 10))
refused = refl
