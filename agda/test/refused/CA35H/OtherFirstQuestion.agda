{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35H: three members and no solve. The two name different pairs, so full equality fails here. With two members it holds.
-- expect: UnequalTerms
-- because: !=
module CA35H.OtherFirstQuestion where

open import Kics.Base
open import CA30R.Spend using (pair)
open import CA33R.Controls using (at-once)
open import CA34H.Cliques using (four)
open import CA32D.Controls using (four-bits)
open import CA35H.Controls
open import CA35H.Observed

accepted : fst (both-say (snd two) (at-once 0)) ≡ snd (both-say (snd two) (at-once 0))
accepted = refl

refused : fst (both-say (snd three) (at-once 0)) ≡ snd (both-say (snd three) (at-once 0))
refused = refl
