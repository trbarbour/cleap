{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA12E: a program whose step has one constructor fewer than the source of `weigh`.
-- Accepted with both: CA12E.Neighbours.weighs°.
-- expect: UnequalTerms
-- because: alteredᴸ (left (left (left z))) (z₁ .fst .snd) z₂ !=
module CA12E.AlteredStep where

open import Kics.Base
open import Kics.Runtime
open import Kics.Types
open import Kics.Examples using (weighᴱ)
open import CA12E.Quiet
open import CA12E.Produce

alteredᴸ : Supply → Natᴸ → Natᴸ → Natᴸ
alteredᴸ s a zeroᴸ           = sucᴸ a
alteredᴸ s a (sucᴸ n)        = sucᴸ (alteredᴸ (left (left (left s))) a n)
alteredᴸ s a (choiceᴺ i l r) = choiceᴺ i (alteredᴸ s a l) (alteredᴸ s a r)
alteredᴸ s a failᴺ           = failᴺ

altered : Quiet weighᴱ alteredᴸ
altered = quietly-for [] alteredᴸ weighᴱ
