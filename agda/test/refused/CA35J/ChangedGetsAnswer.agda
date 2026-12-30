{-# OPTIONS --safe --cubical-compatible #-}

-- The old handle with another number of units, and the claim that the kept answer comes for it
-- expect: UnequalTerms
-- because: declined (why-not
module CA35J.ChangedGetsAnswer where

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

at-one : {c : Code} → Session c → Keeper
at-one S = keeper (owner 7 1 (in-use S)) nothing

accepted : {c : Code} (S : Session c) → fst (delivered short (command (handle 7 1) (units 1) ∷ command (handle 7 1) (units 1) ∷ []) (at-one S))
         ≡ new (answered (replied (grant short 1 S)) (handle 7 2)) ∷ again (answered (replied (grant short 1 S)) (handle 7 2)) ∷ []
accepted S = refl

refused-one : {c : Code} (S : Session c) → fst (delivered short (command (handle 7 1) (units 1) ∷ command (handle 7 1) (units 2) ∷ []) (at-one S))
            ≡ new (answered (replied (grant short 1 S)) (handle 7 2)) ∷ again (answered (replied (grant short 1 S)) (handle 7 2)) ∷ []
refused-one S = refl
