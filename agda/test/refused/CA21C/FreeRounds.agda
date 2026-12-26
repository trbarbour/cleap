{-# OPTIONS --safe --cubical-compatible #-}

-- A count that charges nothing for the beginning of a round, offered with the proof that
-- the store's own count is right.
-- expect: UnequalTerms
-- because: spent-in compressed rs
module CA21C.FreeRounds where

open import Kics.Base
open import Kics.Runtime
open import CA11J.RoundsStores
open import CA20K.Stores using (stored; faithful; spent-in; same-count)
open import CA21C.Compatible
open import CA21C.Controls using (rounds-free)

accepted : {A : Set} (first : Nat) (t : Tree A) → Portable (stored compressed first t) (stored list first t) (λ rs → spent-in compressed rs (by-rounds-in compressed first t))
accepted first t = right-ports (stored compressed first t) (stored list first t) first t (faithful compressed first t) (faithful list first t) _ (λ rs → inl (same-count compressed first t rs))

refused : {A : Set} (first : Nat) (t : Tree A) → Portable (stored compressed first t) (stored list first t) (rounds-free first t)
refused first t = right-ports (stored compressed first t) (stored list first t) first t (faithful compressed first t) (faithful list first t) (rounds-free first t) (λ rs → inl (same-count compressed first t rs))
