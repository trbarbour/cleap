{-# OPTIONS --safe --cubical-compatible #-}

-- The claim that an owner refuses a second demand because the same owner has met one before. A value doesn't know that.
-- expect: UnequalTerms
-- because: done
module CA34J.ForkIsNoFault where

open import Kics.Base
open import CA30J.Controls using (book)
open import CA30J.Tied
open import CA31J.Batch
open import CA33J.Session
open import CA34J.Owner

open Sessions book
open Owners book

accepted : {c : Code} (S : Session c) → let O = owner 7 1 (in-use S) in
           fst (threaded short (command (handle 7 1) (units 1) ∷ command (handle 7 1) (units 5) ∷ []) O) ≡ done (answered (replied (grant short 1 S)) (handle 7 2)) ∷ refused not-current ∷ []
accepted S = refl

refuses-both : {c : Code} (S : Session c) → let O = owner 7 1 (in-use S) in
           (fst (serve short (command (handle 7 1) (units 1)) O) ∷ fst (serve short (command (handle 7 1) (units 5)) O) ∷ []) ≡ done (answered (replied (grant short 1 S)) (handle 7 2)) ∷ refused not-current ∷ []
refuses-both S = refl
