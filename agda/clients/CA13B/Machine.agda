{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13B, the part that runs: CA11F's machine with CA11C's compressed trie in each
-- pending item. The store's lookup and update are CA11C's own. Quotas, phases and the
-- order of the frontier are those of CA11F. No proof is here.
module CA13B.Machine where

open import Kics.Base
open import Kics.Runtime
open import CA11C.Compressed using (Trie; leaf; at; put)
open import CA11F.Machine using (Phase; paused; finished; onto; length)

-- One subtree that is still to be searched, with the decisions of its own path.
record Item (A : Set) : Set where
  constructor item
  field
    fuel    : Nat
    store   : Trie Bool
    subtree : Tree A
open Item public

-- As in CA11F: the answers so far with the last one first, and `cut` once a path has
-- met an open choice without fuel.
record State (A : Set) : Set where
  constructor state
  field
    latest   : List A
    seen     : Status
    frontier : List (Item A)
open State public

start : {A : Set} → Nat → Trie Bool → Tree A → State A
start n t x = state [] exhausted (item n t x ∷ [])

-- Each side of an open choice gets a store made from the parent's. Neither sees the
-- other's, now or after a pause.
advance  : {A : Set} → List A → Status → Nat → Trie Bool → Tree A → List (Item A) → State A
advanceC : {A : Set} → Maybe Bool → List A → Status → Nat → Trie Bool → ID → Tree A → Tree A → List (Item A) → State A
advance vs s n t (ret v)        k = state (v ∷ vs) s k
advance vs s n t (choice i l r) k = advanceC (at t i) vs s n t i l r k
advance vs s n t fail           k = state vs s k
advanceC (just false) vs s n       t i l r k = state vs s (item n t l ∷ k)
advanceC (just true)  vs s n       t i l r k = state vs s (item n t r ∷ k)
advanceC nothing      vs s zero    t i l r k = state vs cut k
advanceC nothing      vs s (suc n) t i l r k = state vs s (item n (put i false t) l ∷ item n (put i true t) r ∷ k)

step : {A : Set} → State A → State A
step (state vs s [])               = state vs s []
step (state vs s (item n t x ∷ k)) = advance vs s n t x k

-- At most that many transitions.
resume : {A : Set} → Nat → State A → State A
resume zero    σ                             = σ
resume (suc q) (state vs s [])               = state vs s []
resume (suc q) (state vs s (item n t x ∷ k)) = resume q (advance vs s n t x k)

-- At most `m` slices, each of at most `q` transitions.
slices : {A : Set} → (m q : Nat) → State A → State A
slices zero    q σ                     = σ
slices (suc m) q (state vs s [])       = state vs s []
slices (suc m) q σ@(state _ _ (_ ∷ _)) = slices m q (resume q σ)

so-far : {A : Set} → State A → List A
so-far σ = onto (latest σ) []

phase : {A : Set} → State A → Phase
phase (state _ s [])      = finished s
phase (state _ _ (_ ∷ _)) = paused

pending : {A : Set} → State A → Nat
pending σ = length (frontier σ)

-- Release: the answers go to the client, and the state keeps the rest of the work.
collect : {A : Set} → State A → List A × State A
collect (state vs s k) = onto vs [] , state [] s k
