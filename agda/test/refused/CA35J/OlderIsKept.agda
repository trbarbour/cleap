{-# OPTIONS --safe --cubical-compatible #-}

-- A demand, a pause, and the claim that the answer to the demand is still kept
-- expect: UnequalTerms
-- because: declined (why-not
module CA35J.OlderIsKept where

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

last-of : {c : Code} → List Command → Session c → Response
last-of Cs S = at-end (fst (delivered short Cs (keeper (owner 7 1 (in-use S)) nothing)))
  where
  at-end : List Response → Response
  at-end []           = declined over
  at-end (r ∷ [])     = r
  at-end (_ ∷ r ∷ rs) = at-end (r ∷ rs)

accepted : {c : Code} (S : Session c) → last-of (command (handle 7 1) (units 1) ∷ command (handle 7 2) pause ∷ command (handle 7 2) pause ∷ []) S ≡ again (paused (handle 7 3))
accepted S = refl

refused-one : {c : Code} (S : Session c) → last-of (command (handle 7 1) (units 1) ∷ command (handle 7 2) pause ∷ command (handle 7 1) (units 1) ∷ []) S
            ≡ again (answered (replied (grant short 1 S)) (handle 7 2))
refused-one S = refl
