{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32N, closed cases with results written by hand. The names are CA31N's: `first-name` has
-- two keys in five nodes, and after a yes to `c` one key in two. `other-name` has one key in three.
module CA32N.Controls where

open import Kics.Base
open import Kics.Runtime
open import CA23R.Routes using (going-on)
open import CA27M.Controls using (c ; in-each-other ; all-eleven)
open import CA29M.Scoped using (only)
open import CA30N.Controls using (in-list)
open import CA31N.Controls using (Name ; first-name ; other-name ; same-name ; tree-of)
open import CA32N.Shelf

-- What a step did: a hit, a miss or a settling, its visits for keys, and the summaries, keys and
-- nodes that the shelf is charged for after it
data Kind : Set where
  hit miss settled : Kind

module For (m : Limits) (meaning : Name → Tree Nat) where
  open Calls {A = Nat} same-name meaning (going-on ret) m public

  Line : Set
  Line = Kind × Nat × Nat × Nat × Nat

  did : List Step → List Line
  did ps = go (session ps [])
    where
    kind : Bool → Kind
    kind true  = hit
    kind false = miss
    numbers : Shelf → Nat × Nat × Nat
    numbers S = how-many S , all-keys S , all-nodes S
    go : List ((Reply ⊎ Nat) × Shelf) → List Line
    go []                 = []
    go ((inl r , S) ∷ rs) = (kind (Reply.from-shelf r) , Reply.prepared r , numbers S) ∷ go rs
    go ((inr v , S) ∷ rs) = (settled , v , numbers S) ∷ go rs

  results : List Step → List (List (Nat × Nat) × Status)
  results ps = go (session ps [])
    where
    go : List ((Reply ⊎ Nat) × Shelf) → List (List (Nat × Nat) × Status)
    go []                 = []
    go ((inl r , _) ∷ rs) = in-list (only (Reply.stream r)) ∷ go rs
    go ((inr _ , _) ∷ rs) = go rs

  asks : Prepare → Name → Decisions → Step
  asks p l δ = a-call (call (label l 9 δ) 9 99 p in-each-other)

  first other : Prepare → Step
  first p = asks p first-name []
  other p = asks p other-name []

module At (most keys nodes : Nat) = For (limits most keys nodes) tree-of

------------------------------------------------------------------------
-- 1. A summary is charged its two numbers, and a repeated call hits.

module Roomy = At 9 99 99

repeat-hit : let open Roomy in did (first (at-once 5) ∷ first (at-once 5) ∷ []) ≡ (miss , 5 , 1 , 2 , 5) ∷ (hit , 0 , 1 , 2 , 5) ∷ []
repeat-hit = refl

too-dear : let open Roomy in did (first (at-once 4) ∷ first (at-once 4) ∷ []) ≡ (miss , 4 , 0 , 0 , 0) ∷ (miss , 4 , 0 , 0 , 0) ∷ []
too-dear = refl

-- One name with two sets of decisions. Whether their parts are shared isn't known, so both are charged.
both-charged : let open Roomy in did (first (at-once 9) ∷ asks (at-once 9) first-name ((c , true) ∷ []) ∷ first (at-once 9) ∷ [])
  ≡ (miss , 5 , 1 , 2 , 5) ∷ (miss , 2 , 2 , 3 , 7) ∷ (hit , 0 , 2 , 3 , 7) ∷ []
both-charged = refl

------------------------------------------------------------------------
-- 2. The limit for nodes. Slots and keys have room in all of these.

both-fit : let open At 9 99 8 in did (first (at-once 9) ∷ other (at-once 9) ∷ first (at-once 9) ∷ []) ≡ (miss , 5 , 1 , 2 , 5) ∷ (miss , 3 , 2 , 3 , 8) ∷ (hit , 0 , 2 , 3 , 8) ∷ []
both-fit = refl

driven-out : let open At 9 99 7 in did (first (at-once 9) ∷ other (at-once 9) ∷ first (at-once 9) ∷ []) ≡ (miss , 5 , 1 , 2 , 5) ∷ (miss , 3 , 1 , 1 , 3) ∷ (miss , 5 , 1 , 2 , 5) ∷ []
driven-out = refl

-- Too large by itself: it isn't kept, drives nothing out, and the call uses it all the same.
rejected : let open At 9 99 4 in did (other (at-once 9) ∷ first (at-once 9) ∷ other (at-once 9) ∷ []) ≡ (miss , 3 , 1 , 1 , 3) ∷ (miss , 5 , 1 , 1 , 3) ∷ (hit , 0 , 1 , 1 , 3) ∷ []
rejected = refl

-- The other two limits still hold by themselves.
no-slot no-key no-node : List Kind
no-slot = kinds (At.did 0 99 99 (At.first 0 99 99 (at-once 9) ∷ At.first 0 99 99 (at-once 9) ∷ []))
  module _ where
  kinds : List (Kind × Nat × Nat × Nat × Nat) → List Kind
  kinds []             = []
  kinds ((k , _) ∷ ks) = k ∷ kinds ks
no-key  = kinds (At.did 9 1 99 (At.first 9 1 99 (at-once 9) ∷ At.first 9 1 99 (at-once 9) ∷ []))
no-node = kinds (At.did 9 99 0 (At.first 9 99 0 (at-once 9) ∷ At.first 9 99 0 (at-once 9) ∷ []))

none-kept : (no-slot ≡ miss ∷ miss ∷ []) × (no-key ≡ miss ∷ miss ∷ []) × (no-node ≡ miss ∷ miss ∷ [])
none-kept = refl , refl , refl

------------------------------------------------------------------------
-- 3. A promise is charged what was promised. No call looks for its keys, and the settling does.

promise : let open Roomy in did (first (for-later 8) ∷ first nothing-kept ∷ settling ∷ first nothing-kept ∷ [])
  ≡ (miss , 0 , 1 , 8 , 8) ∷ (miss , 0 , 1 , 8 , 8) ∷ (settled , 5 , 1 , 2 , 5) ∷ (hit , 0 , 1 , 2 , 5) ∷ []
promise = refl

-- A promise can be broken, and then nothing stays.
broken : let open Roomy in did (first (for-later 4) ∷ settling ∷ first nothing-kept ∷ []) ≡ (miss , 0 , 1 , 4 , 4) ∷ (settled , 4 , 0 , 0 , 0) ∷ (miss , 0 , 0 , 0 , 0) ∷ []
broken = refl

-- A call that finds the keys itself takes the place of the promise.
replaced : let open Roomy in did (first (for-later 8) ∷ first (at-once 9) ∷ settling ∷ []) ≡ (miss , 0 , 1 , 8 , 8) ∷ (miss , 5 , 1 , 2 , 5) ∷ (settled , 0 , 1 , 2 , 5) ∷ []
replaced = refl

-- Nothing of this looks at a tree: Agda computes the shelf for trees that it doesn't know, with
-- a promise that fits, one that is too large, and one that drives the first one out.
unseen : (meaning : Name → Tree Nat) → let open For (limits 9 99 10) meaning in did (first (for-later 8) ∷ other (for-later 11) ∷ other (for-later 3) ∷ [])
  ≡ (miss , 0 , 1 , 8 , 8) ∷ (miss , 0 , 1 , 8 , 8) ∷ (miss , 0 , 1 , 3 , 3) ∷ []
unseen meaning = refl

------------------------------------------------------------------------
-- 4. The replies are the same on every way.

same-replies : (let open Roomy in results (first (for-later 8) ∷ settling ∷ first nothing-kept ∷ first (at-once 9) ∷ [])) ≡ (all-eleven , exhausted) ∷ (all-eleven , exhausted) ∷ (all-eleven , exhausted) ∷ []
same-replies = refl

without-room : (let open At 9 99 0 in results (first (for-later 8) ∷ settling ∷ first nothing-kept ∷ first (at-once 9) ∷ [])) ≡ (all-eleven , exhausted) ∷ (all-eleven , exhausted) ∷ (all-eleven , exhausted) ∷ []
without-room = refl
