{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34P, supported queries. For each question of CA30Q's desk, and for CA30B's and CA32Q's three queries, the
-- number that the caller gives is the target, for all arguments: the proof is `refl`. So their outcomes are the
-- ordinary search's, and nothing reads the number back.
module CA34P.Questions where

open import Kics.Base
open import Kics.Runtime hiding (run)
open import CA15E.Assignments using (Assignment)
open import CA30B.Controls using (args)
open import CA30B.Queries using (both-after-offer ; one-after-offer)
open import CA30Q.Desk using (Question ; change ; weighed ; bundle ; crossed ; kept-and-read ; kept-only ; area ; Posed ; posed ; pose)
open import CA32Q.Queries using (two-hidden-offer)
open import CA34P.Right using (capped-with-right)
open import CA34P.Target

-- A posed question with its target
record Given : Set₁ where
  constructor given
  field
    asked  : Posed
    target : Target (Posed.offer asked) (Posed.args asked)

target-of : (q : Question) → Target (Posed.offer (pose q)) (Posed.args (pose q))
target-of (change t b c)      = t , refl
target-of (weighed t b)       = t , refl
target-of (bundle t b c)      = t , refl
target-of (crossed t)         = t , refl
target-of (kept-and-read t b) = t , refl
target-of (kept-only t b)     = t , refl
target-of (area t b c)        = tt

on-desk : Question → Given
on-desk q = given (pose q) (target-of q)

both-after one-after two-hidden : (t b c : Nat) → Given
both-after t b c = given (posed both-after-offer (args t b c) nothing) (t , refl)
one-after  t b c = given (posed one-after-offer  (args t b c) nothing) (t , refl)
two-hidden t b c = given (posed two-hidden-offer (args t b c) nothing) (t , refl)

-- CA32Q's client on any of them: budget, fuel, probes, credit, guide and earlier decisions
reply : Given → (k m n c : Nat) → Assignment → Decisions → Outcome (Nat × Nat)
reply (given Q t) k m n c = ask-capped-with k m (Posed.offer Q) [] (Posed.args Q) t n c

reply-right : (G : Given) (k m n c : Nat) (g : Assignment) (δ : Decisions) → reply G k m n c g δ ≡ search m δ (Posed.its-tree (Given.asked G))
reply-right (given Q t) k m n c g δ = capped-with-right k m (Posed.offer Q) [] (Posed.args Q) t n c g δ
