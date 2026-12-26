{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23R, closed cases with results written by hand, and wrong ways to go on. The trees
-- `one-of-two`, `one-of-three` and their continuations are CA22J's: the first number costs 1,
-- the second one 1 or 2, and a failed way of the second tree costs 2.
module CA23R.Controls where

open import Kics.Base
open import Kics.Bag using (cong)
open import Kics.Runtime
open import CA13A.Stream using (Stream ; yield ; done ; decode ; walk ; take ; taken)
open import CA13I.Replay using (Trace ; trace)
open import CA20L.Controls using (size)
open import CA20L.Product using (pair)
open import CA22J.Controls using (a ; b ; c ; d ; one-of-two ; one-of-three ; Then ; whole ; rereads ; one-more ; only-five)
open import CA22K.Condition using (trimmed)
open import CA22K.Tests using (settled)
open import CA23R.Routes
open import CA23R.Serve using (Going)

checks : (Check → Set) → Set
checks P = P no-check × (P one-check × P each-time)

------------------------------------------------------------------------
-- 1. Every route goes on alike.

by-route : Then → Check → Nat → Outcome Nat
by-route k r n = decode (Clients.unknown (going-on k) r n [] one-of-two one-of-three)

-- With 3 units the pairs with 5 have one left, and those with 6 have none.
unequal-left : checks λ r → by-route one-more r 3 ≡ outcome (5 ∷ 15 ∷ 5 ∷ 15 ∷ []) cut
unequal-left = refl , refl , refl
-- The third search reads keys of both numbers.
repeated-keys : checks λ r → by-route rereads r 3 ≡ outcome (1 ∷ 2 ∷ 3 ∷ 4 ∷ []) exhausted
repeated-keys = refl , refl , refl
-- The cut comes from the second tree, or from a third search without an answer.
cuts : (checks λ r → by-route only-five r 2 ≡ outcome (5 ∷ 5 ∷ []) cut) × (checks λ r → by-route only-five r 3 ≡ outcome (5 ∷ 5 ∷ []) cut) × (checks λ r → by-route only-five r 4 ≡ outcome (5 ∷ 5 ∷ []) exhausted)
cuts = (refl , refl , refl) , (refl , refl , refl) , (refl , refl , refl)

-- What a client learns at each pair: the decisions, newest first, and the fuel that is left
at-each-pair : checks λ r → Clients.unknown tracing r 3 [] one-of-two one-of-three ≡
  yield (trace (0 , 5) ((b , false) ∷ (a , false) ∷ []) 1) (yield (trace (0 , 6) ((c , false) ∷ (b , true) ∷ (a , false) ∷ []) 0)
  (yield (trace (1 , 5) ((b , false) ∷ (a , true) ∷ []) 1) (yield (trace (1 , 6) ((c , false) ∷ (b , true) ∷ (a , true) ∷ []) 0) (done exhausted))))
at-each-pair = refl , refl , refl

------------------------------------------------------------------------
-- 2. Trees with a common key. The first number 0 is found only after `b` was decided.

late-key two : Tree Nat
late-key = choice a (ret 1) (choice b fail (ret 0))
two      = choice b (ret 5) (ret 6)

shared : Check → Nat → Decisions → Stream (Trace (Nat × Nat))
shared r n δ = Clients.unknown tracing r n δ late-key two

shared-right : checks λ r → shared r 2 [] ≡
  yield (trace (1 , 5) ((b , false) ∷ (a , false) ∷ []) 0) (yield (trace (1 , 6) ((b , true) ∷ (a , false) ∷ []) 0) (yield (trace (0 , 6) ((b , true) ∷ (a , true) ∷ []) 0) (done exhausted)))
shared-right = refl , refl , refl

-- Decided by the caller, `b` is no obstacle: the one check allows the record. The caller's
-- decision stays below those of the pair.
known-before : (settled [] late-key two ≡ false) × (settled ((b , true) ∷ []) (trimmed 2 ((b , true) ∷ []) late-key) (trimmed 2 ((b , true) ∷ []) two) ≡ true)
known-before = refl , refl
shared-known : checks λ r → shared r 2 ((b , true) ∷ []) ≡ yield (trace (1 , 6) ((a , false) ∷ (b , true) ∷ []) 1) (yield (trace (0 , 6) ((a , true) ∷ (b , true) ∷ []) 1) (done exhausted))
shared-known = refl , refl , refl

------------------------------------------------------------------------
-- 3. Wrong ways

-- The permission isn't asked. The first success is right all the same, since no record serves it.
unasked : Nat → Stream (Trace (Nat × Nat))
unasked n = Clients.apart tracing n [] late-key two
Unasked : Set
Unasked = (n : Nat) → unasked n ≡ shared no-check n []
permission-needed : Unasked → ⊥
permission-needed h with cong (λ s → size (answers (decode s))) (h 2)
... | ()
first-two-right : take 2 (unasked 2) ≡ take 2 (shared no-check 2 [])
first-two-right = refl

-- Any client of the pairs, on the trees of section 1
served : Going Nat Nat Nat → Nat → Outcome Nat
served go n = decode (Clients.unknown go one-check n [] one-of-two one-of-three)

-- The third search gets the limit of the whole.
RightWith : (Then → Nat → Going Nat Nat Nat) → Set
RightWith go = (k : Then) (n : Nat) → served (go k n) n ≡ whole k n

own-state whole-limit callers-state cut-forgotten : Then → Nat → Going Nat Nat Nat
own-state     k n m ε x y        = going-on k m ε x y
whole-limit   k n m ε x y        = going-on k n ε x y
callers-state k n m ε x y        = going-on k m [] x y
cut-forgotten k n m ε x y p next = going-on k m ε x y exhausted next

own-state-right : (served (own-state one-more 3) 3 ≡ whole one-more 3) × (served (own-state rereads 3) 3 ≡ whole rereads 3) × (served (own-state only-five 2) 2 ≡ whole only-five 2)
own-state-right = refl , refl , refl

fuel-needed : RightWith whole-limit → ⊥
fuel-needed h with cong (λ o → size (answers o)) (h one-more 3)
... | ()
decisions-needed : RightWith callers-state → ⊥
decisions-needed h with cong (λ o → size (answers o)) (h rereads 3)
... | ()

-- The first number leaves a cut behind. The second one has a pair after it.
cut-first : Tree Nat
cut-first = choice a (choice c (ret 1) (ret 2)) (ret 3)
only-three : Then
only-three (3 , y) = ret y
only-three _       = choice d (choice (true ∷ false ∷ []) fail fail) fail
status-needed : (decode (Clients.unknown (cut-forgotten only-three 3) no-check 3 [] cut-first (ret 0)) ≡ outcome (0 ∷ []) exhausted)
              × (search 3 [] (pair cut-first (ret 0) >>=ᵀ only-three) ≡ outcome (0 ∷ []) cut)
status-needed = refl , refl
