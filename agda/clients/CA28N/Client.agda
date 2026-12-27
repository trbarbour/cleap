{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28N, CA25O's client that waits without a limit, with its work before the first answer.
-- That work is the search for the pairs and the client's own at each of them. Nothing else can be
-- in it, since the client prepares nothing before (CA25O's `nothing-before`). The proofs are in
-- CA28N.First.
module CA28N.Client where

open import Kics.Base
open import Kics.Runtime
open import CA13A.Stream using (yield)
open import CA13I.Replay using (Trace ; trace ; made)
open import CA20L.Priced using (gather)
open import CA22J.Continue using (Client ; with-way)
open import CA22K.Condition using (trimmed)
open import CA22K.Tests using (settled ; clear ; distinct)
open import CA23R.Routes using (Check ; no-check ; one-check ; each-time)
open import CA23R.Serve
open import CA25O.Delay using (Way)
open import CA28N.Later

private variable
  A B C : Set

------------------------------------------------------------------------
-- A pair as a client gets it: the fuel that is left, all decisions of its place, and both values

record Spot (A B : Set) : Set where
  constructor spot
  field
    fuel : Nat
    all  : Decisions
    one  : A
    two  : B
open Spot public

Paced : Set → Set → Set → Set
Paced A B C = Spot A B → Later C

-- The search for the pairs alone, as a client that gives back what it gets
here-it-is : Going A B (Spot A B)
here-it-is m ε a b p next = yield (spot m ε a b) (next p)
spots : Client A B (Spot A B)
spots m ε a b = outcome (spot m ε a b ∷ []) exhausted

-- The second tree below one first success
below : Decisions → Tree B → Trace A → Road (Spot A B)
below δ u x = shareᴸ (made x ++ δ) λ ε → road (λ l o b → spot l (o ++ ε) (Trace.value x) b) (Trace.spare x) [] ε u exhausted end

firsts : Nat → Decisions → Tree A → Road (Trace A)
firsts n δ t = road (λ n own a → trace a own n) n [] δ t exhausted end

-- All pairs in the order of the search, with each node of both trees that it looks at
pairs : Nat → Decisions → Tree A → Tree B → Road (Spot A B)
pairs n δ t u = flatten (below δ u) (firsts n δ t) exhausted

------------------------------------------------------------------------
-- The client. `go` is the landed one, and `g` is the same with its work.

module Measured {A B C : Set} (go : Going A B C) (g : Paced A B C) where
  open Engine go using (afresh ; listed ; either)

  at : Way (Spot A B) C
  at s = go (fuel s) (all s) (one s) (two s)

  one-success : Decisions → Tree B → Trace A → Later C
  one-success δ u x = ask g at (below δ u x) exhausted

  delaying : (Decisions → Bool) → Nat → Decisions → Tree A → Tree B → Tree B → Later C
  delaying allow n δ t u v = shareᴸ (gather with-way n 0 [] δ v) λ r →
    ask (one-success δ u) (λ x → either (allow (made x)) δ u r x) (firsts n δ t) exhausted

  unknown : Check → Nat → Decisions → Tree A → Tree B → Later C
  unknown no-check  n δ t u = delaying (λ _ → false) n δ t u u
  unknown one-check n δ t u = shareᴸ (trimmed n δ u) λ v → shareᴸ (settled δ (trimmed n δ t) v) λ c → delaying (λ _ → c) n δ t u v
  unknown each-time n δ t u = shareᴸ (trimmed n δ u) λ v → shareᴸ (distinct v) λ ks → delaying (λ own → clear own ks) n δ t u v

------------------------------------------------------------------------
-- A client that searches a further tree at each pair. Each node of that tree is work.

looking : (A × B → Tree C) → Paced A B C
looking more s = first (road (λ _ _ c → c) (fuel s) [] (all s) (more (one s , two s)) exhausted end)

-- The simplest ones are tests.
testing : (A × B → Bool) → A × B → Tree (A × B)
testing f x = by (f x)
  module Testing where
  by : Bool → Tree _
  by true  = ret x
  by false = fail
