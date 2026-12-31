{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36J, the bundle queries of CA35I after any number of stops. If the last status is
-- `exhausted`, all rows that were shown are those of the source program, each as often
-- (`each-once`). CA36J.Stops has the rest, for any queries.
module CA36J.Right where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Meaning.Demand using (nat; _⊗_; _yields_)
open import Search.Certificate
open import CA11J.Rounds using (Request)
open import CA22B.Text using (Symbol)
open import CA22M.Client using (Shown)
open import CA29A.Clients using (bundle-certified; module Bundle)
open import CA35I.Bundles
open import CA35I.Whole using (rows; last-status)
open import CA36J.Stops

each-once : (b t c first : Nat) {rs : List Request} {os : List (Shown (Nat × Nat))} {text : List Symbol} → Kept bundles (bundle b t c) first rs os text
          → Exhausted (last-status cut os) → (v : Nat × Nat) → v ∈ rows os ≅ _yields_ {nat ⊗ nat} (Bundle.source-of b t c) v
each-once b t c first k x v = nothing-lost bundles (bundle b t c) first k n x y v ∘≅ Certificate.complete (bundle-certified b t c n) y
  where
  n = height (tree-of (bundle b t c))
  y = exhausts n [] (tree-of (bundle b t c)) (≤-refl n)
