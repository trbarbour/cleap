{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11F, the part that runs: the search of Kics.Runtime as a machine that can
-- stop after any number of transitions and go on later. What is still to be done is
-- data, the `frontier`. Each pending item has its own remaining fuel and the
-- decisions of its own path, so nothing is ever looked up in a sibling, and going on
-- needs neither the root nor what was done before. No proof is here.
module CA11F.Machine where

open import Kics.Base
open import Kics.Runtime

-- One subtree that is still to be searched.
record Item (A : Set) : Set where
  constructor item
  field
    fuel    : Nat           -- the open choices that this path may still make
    path    : Decisions     -- those that were made on the way here
    subtree : Tree A
open Item public

-- `latest` has the answers so far, the last one first, so that adding one takes one
-- step. `seen` is `cut` once a path has met an open choice without fuel. A pause
-- changes neither. The frontier's first item is the leftmost.
record State (A : Set) : Set where
  constructor state
  field
    latest   : List A
    seen     : Status
    frontier : List (Item A)
open State public

start : {A : Set} → Nat → Decisions → Tree A → State A
start n δ t = state [] exhausted (item n δ t ∷ [])

------------------------------------------------------------------------
-- Transitions

-- What one transition does with the leftmost item, given what is behind it.
advance  : {A : Set} → List A → Status → Nat → Decisions → Tree A → List (Item A) → State A
advanceC : {A : Set} → Maybe Bool → List A → Status → Nat → Decisions → ID → Tree A → Tree A → List (Item A) → State A
advance vs s n δ (ret v)        k = state (v ∷ vs) s k
advance vs s n δ (choice i l r) k = advanceC (decided i δ) vs s n δ i l r k
advance vs s n δ fail           k = state vs s k
advanceC (just false) vs s n       δ i l r k = state vs s (item n δ l ∷ k)
advanceC (just true)  vs s n       δ i l r k = state vs s (item n δ r ∷ k)
advanceC nothing      vs s zero    δ i l r k = state vs cut k
advanceC nothing      vs s (suc n) δ i l r k = state vs s (item n ((i , false) ∷ δ) l ∷ item n ((i , true) ∷ δ) r ∷ k)

step : {A : Set} → State A → State A
step (state vs s [])               = state vs s []
step (state vs s (item n δ t ∷ k)) = advance vs s n δ t k

-- At most that many transitions. It stops at once when nothing is pending, so a quota
-- that is far too large costs nothing.
resume : {A : Set} → Nat → State A → State A
resume zero    σ                             = σ
resume (suc q) (state vs s [])               = state vs s []
resume (suc q) (state vs s (item n δ t ∷ k)) = resume q (advance vs s n δ t k)

-- At most `m` slices, each of at most `q` transitions, with a pause after each.
slices : {A : Set} → (m q : Nat) → State A → State A
slices zero    q σ                 = σ
slices (suc m) q (state vs s [])   = state vs s []
slices (suc m) q σ@(state _ _ (_ ∷ _)) = slices m q (resume q σ)

------------------------------------------------------------------------
-- What can be seen at a pause

-- The first list reversed, then the second.
onto : {A : Set} → List A → List A → List A
onto []       ys = ys
onto (x ∷ xs) ys = onto xs (x ∷ ys)

so-far : {A : Set} → State A → List A
so-far σ = onto (latest σ) []

-- `paused` and `cut` are different things: the first says that work is pending, the
-- second that a finished run left paths out. A paused run may have been cut already.
data Phase : Set where
  paused   : Phase
  finished : Status → Phase

phase : {A : Set} → State A → Phase
phase (state _ s [])      = finished s
phase (state _ _ (_ ∷ _)) = paused

length : {A : Set} → List A → Nat
length []       = zero
length (_ ∷ xs) = suc (length xs)

pending : {A : Set} → State A → Nat
pending σ = length (frontier σ)

-- Take the answers out, and leave the rest of the work. A client that reads its
-- answers slice by slice doesn't keep them here.
collect : {A : Set} → State A → List A × State A
collect (state vs s k) = onto vs [] , state [] s k
