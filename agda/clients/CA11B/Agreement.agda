{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11B: all engines return one outcome, for every tree, every fuel and every
-- state that they are started in. The same answers in the same order, and the same
-- status, so also after a cut. This holds before and after a change of the runtime's
-- `join` to the one that waits.
module CA11B.Agreement where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime
open import CA10C.Postponed using (postpone; postponed; same-search)
open import CA10D.Agreement using (start; same-outcome)
open import CA10J.Agreement using (waits)
open import CA11B.Strict
open import CA11B.Reference using (strict-same; strictᵗ-same)
open import CA11B.Engines

same-joins : {A : Set} (o p : Outcome A) → strictly o p ≡ postpone o p
same-joins o p = refl

-- The strict join and the one that waits, from any state, with each store.
lists-agree : {A : Set} (n : Nat) (δ : Decisions) (t : Tree A) → strict n δ t ≡ postponed n δ t
lists-agree n δ t = trans (strict-same n δ t) (sym (same-search n δ t))

one-outcome : {A : Set} (s : Store) (j : Join) (n : Nat) (t : Tree A) → searchWith s j n t ≡ search n [] t
one-outcome list strictJoin  n t = strict-same n [] t
one-outcome list waitingJoin n t = same-search n [] t
one-outcome list currentJoin n t = refl
one-outcome trie strictJoin  n t = strictᵗ-same n start t
one-outcome trie waitingJoin n t = waits n start t
one-outcome trie currentJoin n t = same-outcome n t

-- So whatever a client computes from an outcome is the same for any two engines.
any-client : {A B : Set} (observe : Outcome A → B) (s s′ : Store) (j j′ : Join) (n : Nat) (t : Tree A)
           → observe (searchWith s j n t) ≡ observe (searchWith s′ j′ n t)
any-client observe s s′ j j′ n t = cong observe (trans (one-outcome s j n t) (sym (one-outcome s′ j′ n t)))
