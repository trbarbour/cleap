{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA17D, the part that runs: CA14G's search that keeps what waits (`Keep`), with
-- CA11C's compressed trie in each pending item and in each choice that waits. The
-- transitions, the order and the counting are those of `Keep`; the lookup and the update
-- are CA11C's own. No proof is here.
module CA17D.Machine where

open import Kics.Base
open import Kics.Runtime
open import CA11C.Compressed using (Trie; leaf; at; put)
open import CA11F.Machine using (onto)
open import CA13B.Machine using (Item; item; fuel; store; subtree) public
open import CA14G.Machine using (module Keep)

-- An open choice that the limit left, with the decisions of its own path. Its sides'
-- stores are made when it is opened, not before.
record Waiting (A : Set) : Set where
  constructor waits
  field
    path  : Trie Bool
    key   : ID
    left′ right′ : Tree A
open Waiting public

record State (A : Set) : Set where
  constructor state
  field
    latest : List A
    now    : List (Item A)
    later  : List (Waiting A)
open State public

start : {A : Set} → Nat → Trie Bool → Tree A → State A
start n t x = state [] (item n t x ∷ []) []

advance  : {A : Set} → List A → List (Waiting A) → Nat → Trie Bool → Tree A → List (Item A) → State A
advanceC : {A : Set} → Maybe Bool → List A → List (Waiting A) → Nat → Trie Bool → ID → Tree A → Tree A → List (Item A) → State A
advance vs ws n t (ret v)        k = state (v ∷ vs) k ws
advance vs ws n t (choice i l r) k = advanceC (at t i) vs ws n t i l r k
advance vs ws n t fail           k = state vs k ws
advanceC (just false) vs ws n       t i l r k = state vs (item n t l ∷ k) ws
advanceC (just true)  vs ws n       t i l r k = state vs (item n t r ∷ k) ws
advanceC nothing      vs ws zero    t i l r k = state vs k (waits t i l r ∷ ws)
advanceC nothing      vs ws (suc n) t i l r k = state vs (item n (put i false t) l ∷ item n (put i true t) r ∷ k) ws

resume : {A : Set} → Nat → State A → State A
resume zero    σ                              = σ
resume (suc q) (state vs [] ws)               = state vs [] ws
resume (suc q) (state vs (item n t x ∷ k) ws) = resume q (advance vs ws n t x k)

opened : {A : Set} → Nat → List (Waiting A) → List (Item A) → List (Item A)
opened g []                   k = k
opened g (waits t i l r ∷ ws) k = opened g ws (item g (put i false t) l ∷ item g (put i true t) r ∷ k)

raise : {A : Set} → Nat → State A → State A
raise g (state vs [] ws)        = state vs (opened g ws []) []
raise g σ@(state _ (_ ∷ _) _)   = σ

collect : {A : Set} → State A → List A × State A
collect (state vs k ws) = onto vs [] , state [] k ws

finished : {A : Set} → List (Waiting A) → Status
finished []      = exhausted
finished (_ ∷ _) = cut

record Search (A : Set) : Set where
  constructor search′
  field
    gap  : Nat
    now′ : State A
open Search public

tick : {A : Set} → (Nat → Nat) → Search A → Search A
tick grow s@(search′ g (state vs [] []))             = s
tick grow (search′ g (state vs [] ws@(_ ∷ _)))       = search′ (grow g) (state vs (opened g ws []) [])
tick grow (search′ g (state vs (item n t x ∷ k) ws)) = search′ g (advance vs ws n t x k)

ask : {A : Set} → (Nat → Nat) → (k q : Nat) → Search A → Search A
ask grow zero    q       s                                          = s
ask grow (suc k) zero    s                                          = s
ask grow (suc k) (suc q) s@(search′ g (state vs [] []))             = s
ask grow (suc k) (suc q) (search′ g (state vs [] ws@(_ ∷ _)))       = ask grow (suc k) q (search′ (grow g) (state vs (opened g ws []) []))
ask grow (suc k) (suc q) (search′ g (state vs (item n t x ∷ p) ws)) = ask grow (Keep.still x k) q (search′ g (advance vs ws n t x p))

opening : {A : Set} → Nat → Nat → Tree A → Search A
opening n g x = search′ g (start n leaf x)

-- A client: any list of requests, each for k answers within q transitions.
requests : {A : Set} → (Nat → Nat) → List (Nat × Nat) → Search A → List (List A) × Search A
requests grow []             s = [] , s
requests grow ((k , q) ∷ qs) s = (fst c ∷ fst r) , snd r
  where
  a = ask grow k q s
  c = collect (now′ a)
  r = requests grow qs (search′ (gap a) (snd c))
