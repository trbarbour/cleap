{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA14G, the parts that run: a search that goes depth first up to a limit on the
-- price, and then raises the limit. There are two of them. `Keep` keeps each open choice
-- at which the limit stopped it, and goes on from there. `Again` goes back to the root,
-- as classic iterative deepening does, and is silent up to the old limit. Both can pause
-- after any transition, as CA11F's machine can. No proof is here.
module CA14G.Machine where

open import Kics.Base
open import Kics.Runtime
open import CA11F.Machine using (Item; item; onto) public

-- An open choice that the limit left, with the decisions of its own path.
record Waiting (A : Set) : Set where
  constructor waits
  field
    path  : Decisions
    key   : ID
    left′ right′ : Tree A
open Waiting public

------------------------------------------------------------------------
-- The one that keeps what waits

module Keep where

  -- `now` is the frontier of this round, its leftmost item first. `latest` and `later`
  -- have what came last first.
  record State (A : Set) : Set where
    constructor state
    field
      latest : List A
      now    : List (Item A)
      later  : List (Waiting A)
  open State public

  start : {A : Set} → Nat → Decisions → Tree A → State A
  start n δ t = state [] (item n δ t ∷ []) []

  -- CA11F's transition, but a choice without fuel is kept.
  advance  : {A : Set} → List A → List (Waiting A) → Nat → Decisions → Tree A → List (Item A) → State A
  advanceC : {A : Set} → Maybe Bool → List A → List (Waiting A) → Nat → Decisions → ID → Tree A → Tree A → List (Item A) → State A
  advance vs ws n δ (ret v)        k = state (v ∷ vs) k ws
  advance vs ws n δ (choice i l r) k = advanceC (decided i δ) vs ws n δ i l r k
  advance vs ws n δ fail           k = state vs k ws
  advanceC (just false) vs ws n       δ i l r k = state vs (item n δ l ∷ k) ws
  advanceC (just true)  vs ws n       δ i l r k = state vs (item n δ r ∷ k) ws
  advanceC nothing      vs ws zero    δ i l r k = state vs k (waits δ i l r ∷ ws)
  advanceC nothing      vs ws (suc n) δ i l r k = state vs (item n ((i , false) ∷ δ) l ∷ item n ((i , true) ∷ δ) r ∷ k) ws

  -- At most that many transitions in this round.
  resume : {A : Set} → Nat → State A → State A
  resume zero    σ                              = σ
  resume (suc q) (state vs [] ws)               = state vs [] ws
  resume (suc q) (state vs (item n δ t ∷ k) ws) = resume q (advance vs ws n δ t k)

  -- Both sides of each choice that waited, with fuel g, in the order of the tree.
  opened : {A : Set} → Nat → List (Waiting A) → List (Item A) → List (Item A)
  opened g []                   k = k
  opened g (waits δ i l r ∷ ws) k = opened g ws (item g ((i , false) ∷ δ) l ∷ item g ((i , true) ∷ δ) r ∷ k)

  -- A new round, with the limit raised by g + 1: the open choice itself costs one. While
  -- the old round isn't over this does nothing.
  raise : {A : Set} → Nat → State A → State A
  raise g (state vs [] ws)        = state vs (opened g ws []) []
  raise g σ@(state _ (_ ∷ _) _)   = σ

  collect : {A : Set} → State A → List A × State A
  collect (state vs k ws) = onto vs [] , state [] k ws

  finished : {A : Set} → List (Waiting A) → Status
  finished []      = exhausted
  finished (_ ∷ _) = cut

  ----------------------------------------------------------------------
  -- On demand: `ask k q` goes on, through as many rounds as it takes, until there are k
  -- answers more, or nothing is left, or q transitions are spent. A new round counts as
  -- one of them. `grow` says how the step from one limit to the next changes.

  record Search (A : Set) : Set where
    constructor search′
    field
      gap : Nat
      now′ : State A
  open Search public

  tick : {A : Set} → (Nat → Nat) → Search A → Search A
  tick grow s@(search′ g (state vs [] []))             = s
  tick grow (search′ g (state vs [] ws@(_ ∷ _)))       = search′ (grow g) (state vs (opened g ws []) [])
  tick grow (search′ g (state vs (item n δ t ∷ k) ws)) = search′ g (advance vs ws n δ t k)

  -- What is still wanted, after the next transition.
  still : {A : Set} → Tree A → Nat → Nat
  still (ret _)        k = k
  still (choice _ _ _) k = suc k
  still fail           k = suc k

  ask : {A : Set} → (Nat → Nat) → (k q : Nat) → Search A → Search A
  ask grow zero    q       s                                          = s
  ask grow (suc k) zero    s                                          = s
  ask grow (suc k) (suc q) s@(search′ g (state vs [] []))             = s
  ask grow (suc k) (suc q) (search′ g (state vs [] ws@(_ ∷ _)))       = ask grow (suc k) q (search′ (grow g) (state vs (opened g ws []) []))
  ask grow (suc k) (suc q) (search′ g (state vs (item n δ t ∷ p) ws)) = ask grow (still t k) q (search′ g (advance vs ws n δ t p))

------------------------------------------------------------------------
-- The one that begins again

module Again where

  -- `before n g`: n more open choices were already searched in an earlier round, and then
  -- the next one and g more are new. `within g`: this is new, and may cost g more.
  data Left : Set where
    before : Nat → Nat → Left
    within : Nat → Left

  record Item′ (A : Set) : Set where
    constructor item′
    field
      left″   : Left
      path′   : Decisions
      subtree : Tree A
  open Item′ public

  record State (A : Set) : Set where
    constructor state
    field
      latest   : List A
      seen     : Status
      frontier : List (Item′ A)
  open State public

  -- The first round, and one that raises the limit from n by g + 1. The tree is given
  -- each time, so whoever calls this can have it built anew.
  start : {A : Set} → Nat → Decisions → Tree A → State A
  start n δ t = state [] exhausted (item′ (within n) δ t ∷ [])

  restart : {A : Set} → (n g : Nat) → Decisions → Tree A → State A
  restart n g δ t = state [] exhausted (item′ (before n g) δ t ∷ [])

  -- An answer within the old limit was returned in an earlier round.
  landed : {A : Set} → Left → A → List A → Status → List (Item′ A) → State A
  landed (before _ _) v vs s k = state vs s k
  landed (within _)   v vs s k = state (v ∷ vs) s k

  advance  : {A : Set} → List A → Status → Left → Decisions → Tree A → List (Item′ A) → State A
  advanceC : {A : Set} → Maybe Bool → List A → Status → Left → Decisions → ID → Tree A → Tree A → List (Item′ A) → State A
  advance vs s f δ (ret v)        k = landed f v vs s k
  advance vs s f δ (choice i l r) k = advanceC (decided i δ) vs s f δ i l r k
  advance vs s f δ fail           k = state vs s k
  advanceC (just false) vs s f                  δ i l r k = state vs s (item′ f δ l ∷ k)
  advanceC (just true)  vs s f                  δ i l r k = state vs s (item′ f δ r ∷ k)
  advanceC nothing      vs s (before zero g)    δ i l r k = state vs s (item′ (within g) ((i , false) ∷ δ) l ∷ item′ (within g) ((i , true) ∷ δ) r ∷ k)
  advanceC nothing      vs s (before (suc n) g) δ i l r k = state vs s (item′ (before n g) ((i , false) ∷ δ) l ∷ item′ (before n g) ((i , true) ∷ δ) r ∷ k)
  advanceC nothing      vs s (within zero)      δ i l r k = state vs cut k
  advanceC nothing      vs s (within (suc n))   δ i l r k = state vs s (item′ (within n) ((i , false) ∷ δ) l ∷ item′ (within n) ((i , true) ∷ δ) r ∷ k)

  resume : {A : Set} → Nat → State A → State A
  resume zero    σ                             = σ
  resume (suc q) (state vs s [])               = state vs s []
  resume (suc q) (state vs s (item′ f δ t ∷ k)) = resume q (advance vs s f δ t k)
