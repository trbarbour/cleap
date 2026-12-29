{-# OPTIONS --safe --cubical-compatible #-}

-- A demand while the ticket waits, with the claim that its handle is used up by that. A refused command changes nothing.
-- expect: UnequalTerms
-- because: 3 != 4
module CA34J.RefusalUsesHandle where

open import Kics.Base
open import CA30J.Controls using (book)
open import CA30J.Tied
open import CA31J.Batch
open import CA34J.Owner

open Desk book
open Owners book

accepted : (T : Ticket) → turn (snd (serve short (command (handle 7 3) (units 1)) (owner 7 3 (waiting T)))) ≡ 3
accepted T = refl

wrong : (T : Ticket) → turn (snd (serve short (command (handle 7 3) (units 1)) (owner 7 3 (waiting T)))) ≡ 4
wrong T = refl
