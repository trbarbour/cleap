{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20H, the boundary that wasn't taken. An opaque `once` also keeps one search when it
-- is compiled. But a proof can't see through it, so each landed proof that computes with a
-- report would need a rewriting step. The twin is the boundary that CA15E now has.
-- expect: UnequalTerms
-- because: when checking that the expression refl has type
module CA20H.OpaqueBoundary where

open import Kics.Base
open import CA15E.Prune

once : {A B : Set} → (A → B) → A → B
once f x = f x

opaque
  closed-once : {A B : Set} → (A → B) → A → B
  closed-once f x = f x

accepted : {n : Nat} {A : Set} (R : Report n A) → once visit R ≡ visit R
accepted R = refl

wrong : {n : Nat} {A : Set} (R : Report n A) → closed-once visit R ≡ visit R
wrong R = refl
