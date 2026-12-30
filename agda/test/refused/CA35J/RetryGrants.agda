{-# OPTIONS --safe --cubical-compatible #-}

-- The claim that a demand which is delivered once more moves the owner on
-- expect: UnequalTerms
-- because: 2 != 3
module CA35J.RetryGrants where

open import Kics.Base
open import CA30J.Controls using (book)
open import CA30J.Tied
open import CA31J.Batch
open import CA33J.Session
open import CA34J.Owner
open import CA35J.Recovery

open Sessions book
open Owners book
open Keepers book

turn-after : {c : Code} → List Command → Session c → Nat
turn-after Cs S = turn (holder (snd (delivered short Cs (keeper (owner 7 1 (in-use S)) nothing))))

accepted : {c : Code} (S : Session c) → turn-after (command (handle 7 1) (units 1) ∷ command (handle 7 1) (units 1) ∷ []) S ≡ 2
accepted S = refl

refused-one : {c : Code} (S : Session c) → turn-after (command (handle 7 1) (units 1) ∷ command (handle 7 1) (units 1) ∷ []) S ≡ 3
refused-one S = refl
