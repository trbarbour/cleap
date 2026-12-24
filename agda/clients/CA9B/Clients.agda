{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA9B, the first route: a relation between states, and the theorem that no
-- client can tell related states apart.
module CA9B.Clients where

open import Kics.Base
open import CA9B.Keys
open import CA9B.Contract

------------------------------------------------------------------------
-- The clients. What comes after a lookup may depend on its answer. The type names
-- no state, so a client can't inspect one.

data Client (K V A : Set) : Set where
  done : A → Client K V A
  ask  : K → (Maybe V → Client K V A) → Client K V A
  put  : K → V → Client K V A → Client K V A

run : {K V A : Set} (S : Store K V) → Client K V A → Store.State S → A × Store.State S
run S (done a)    s = a , s
run S (ask k c)   s = run S (c (Store.lookup S s k)) s
run S (put k v c) s = run S c (Store.update S k v s)

------------------------------------------------------------------------
-- States agree when every lookup does

Agree : {K V : Set} (S T : Store K V) → Store.State S → Store.State T → Set
Agree {K} S T s t = (k : K) → Store.lookup S s k ≡ Store.lookup T t k

sym : {A : Set} {a b : A} → a ≡ b → b ≡ a
sym refl = refl

infixr 5 _then_
_then_ : {A : Set} {a b c : A} → a ≡ b → b ≡ c → a ≡ c
refl then q = q

module _ {K V : Set} (S T : Store K V) (_≟_ : Decides K) (lawS : Lawful S) (lawT : Lawful T) where
  private
    module S = Store S
    module T = Store T
    module LS = Lawful lawS
    module LT = Lawful lawT

  agree-empty : Agree S T S.empty T.empty
  agree-empty k = LS.empties k then sym (LT.empties k)

  agree-update : (k : K) (v : V) (s : S.State) (t : T.State)
               → Agree S T s t → Agree S T (S.update k v s) (T.update k v t)
  agree-update k v s t a j with k ≟ j
  ... | yes refl = LS.same k v s then sym (LT.same k v t)
  ... | no k≢j   = LS.others k v s j k≢j then a j then sym (LT.others k v t j k≢j)

  -- The client theorem: equal results, and final states that agree again.
  same-run : {A : Set} (c : Client K V A) (s : S.State) (t : T.State) → Agree S T s t
           → (fst (run S c s) ≡ fst (run T c t)) × Agree S T (snd (run S c s)) (snd (run T c t))
  same-run (done _)    s t a = refl , a
  same-run (ask k c)   s t a rewrite a k = same-run (c (T.lookup t k)) s t a
  same-run (put k v c) s t a = same-run c (S.update k v s) (T.update k v t) (agree-update k v s t a)

  from-empty : {A : Set} (c : Client K V A) → fst (run S c S.empty) ≡ fst (run T c T.empty)
  from-empty c = fst (same-run c S.empty T.empty agree-empty)

-- Agreement is all that clients see: states with equal results for the clients
-- that make one lookup agree already. This needs no law.
only-agreement : {K V : Set} (S T : Store K V) (s : Store.State S) (t : Store.State T)
               → ((c : Client K V (Maybe V)) → fst (run S c s) ≡ fst (run T c t)) → Agree S T s t
only-agreement S T s t equal k = equal (ask k done)
