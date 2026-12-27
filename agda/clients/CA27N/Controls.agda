{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27N, closed cases with results written by hand.
module CA27N.Controls where

open import Kics.Base
open import Kics.Runtime
open import CA13I.Replay using (Trace ; trace)
open import CA20L.Priced using (gather ; select)
open import CA24N.Reach using (module Reached-pairs)
open import CA24N.Reuse using (less-fuel)
open import CA27N.Again
open import CA27N.Reads

a k₁ k₂ y z : ID
a  = left []
k₁ = right []
k₂ = left (left [])
y  = left (right [])
z  = right (left [])

how-many : {X : Set} → List X → Nat
how-many []       = 0
how-many (_ ∷ xs) = suc (how-many xs)

-- First k₁ and then k₂, and on the other side of `a` first k₂ and then k₁
both-orders : Tree Nat
both-orders = choice a (choice k₁ (choice k₂ (ret 0) (ret 1)) (ret 2)) (choice k₂ (choice k₁ (ret 3) (ret 4)) (ret 5))

-- It asks for k₂ only if k₁ is `false`.
second : Tree Nat
second = choice k₁ (choice k₂ (ret 10) (ret 11)) (ret 12)

all-seven : List (Nat × Nat)
all-seven = (0 , 10) ∷ (1 , 11) ∷ (2 , 12) ∷ (3 , 10) ∷ (4 , 12) ∷ (5 , 11) ∷ (5 , 12) ∷ []

------------------------------------------------------------------------
-- Records that serve again. The success 3 has the bits of 0 in the other order. 4 has decided k₂ too,
-- which nobody asks for once k₁ is `true`, and so it can have the record of 2.

by-what-is-read : pairs-with by-reading 9 9 [] both-orders second _,_ ≡ (outcome all-seven exhausted , 4)
by-what-is-read = refl

by-all-names : pairs-with by-all 9 9 [] both-orders second _,_ ≡ (outcome all-seven exhausted , 5)
by-all-names = refl

-- A sorted list of the short history finds the other order as well, and is as strict as the answers on all names.
by-sorted-list : pairs-with by-list 9 9 [] both-orders second _,_ ≡ (outcome all-seven exhausted , 5)
by-sorted-list = refl

-- CA24N compares lists as they came, and so each success has a record of its own.
by-lists : Reached-pairs.from-store less-fuel 9 9 [] both-orders second (λ o s → o , how-many s) ≡ (outcome all-seven exhausted , 6)
by-lists = refl

-- A record that serves again gives every pair the decisions of its own way, in their own order.
the-other-order : traces-with by-reading 9 9 [] (choice a (choice k₁ (choice k₂ (ret 0) fail) fail) (choice k₂ (choice k₁ (ret 3) fail) fail)) (choice k₁ (choice y (ret 10) (ret 11)) fail) _,_
                ≡ (outcome ( trace (0 , 10) ((y , false) ∷ (k₂ , false) ∷ (k₁ , false) ∷ (a , false) ∷ []) 5
                           ∷ trace (0 , 11) ((y , true) ∷ (k₂ , false) ∷ (k₁ , false) ∷ (a , false) ∷ []) 5
                           ∷ trace (3 , 10) ((y , false) ∷ (k₁ , false) ∷ (k₂ , false) ∷ (a , true) ∷ []) 5
                           ∷ trace (3 , 11) ((y , true) ∷ (k₁ , false) ∷ (k₂ , false) ∷ (a , true) ∷ []) 5 ∷ []) exhausted , 1)
the-other-order = refl

-- Without a store, and with one place, the pairs are the same.
small-stores : (pairs-with by-reading 0 9 [] both-orders second _,_ ≡ (outcome all-seven exhausted , 0))
             × (pairs-with by-reading 1 9 [] both-orders second _,_ ≡ (outcome all-seven exhausted , 1))
small-stores = refl , refl

------------------------------------------------------------------------
-- What is read, the last name first. A decided name is read, and one that the search decided itself isn't read again.

names-read : (as-read second 9 [] ≡ k₂ ∷ k₁ ∷ []) × (as-read second 9 ((k₁ , true) ∷ []) ≡ k₁ ∷ []) × (as-read (choice y (choice y (ret 1) (ret 2)) (ret 3)) 9 [] ≡ y ∷ [])
names-read = refl , refl , refl

-- The name at which the fuel ends is read. Another history may have decided it, and go on.
the-last-is-read : (as-read second 0 [] ≡ k₁ ∷ []) × (as-read second 1 [] ≡ k₂ ∷ k₁ ∷ [])
the-last-is-read = refl , refl

------------------------------------------------------------------------
-- ONE NAME LESS, and it is wrong. k₁ alone is taken for the key. The success 1 gets the record of 0,
-- in which k₂ is `false`, and the pair (1 , 11) is replaced by (1 , 10).

the-record : Decisions → Nat → List (Nat × Nat)
the-record σ x = answers (select (λ _ b → x , b) 7 (gather (λ _ b → b) 7 0 [] σ second))

passes-on : List ID → (σ₁ σ₂ : Decisions) → Bool
passes-on ks σ₁ σ₂ = agrees (answers-on ks σ₁) σ₂

of-0 of-1 : Decisions
of-0 = (k₂ , false) ∷ (k₁ , false) ∷ []
of-1 = (k₂ , true) ∷ (k₁ , false) ∷ []

a-wrong-pair : (passes-on (k₁ ∷ []) of-0 of-1 ≡ true) × (the-record of-0 1 ≡ (1 , 10) ∷ []) × (the-record of-1 1 ≡ (1 , 11) ∷ [])
a-wrong-pair = refl , refl , refl

-- The two that are read tell them apart.
both-names : (as-read second 7 of-0 ≡ k₂ ∷ k₁ ∷ []) × (passes-on (k₂ ∷ k₁ ∷ []) of-0 of-1 ≡ false)
both-names = refl , refl

------------------------------------------------------------------------
-- THE FUEL LEFT OUT, and it is wrong. A record made with one unit doesn't know what lies behind two choices.

two-deep : Tree Nat
two-deep = choice y (choice z (ret 5) (ret 6)) (ret 7)

served-from : (made has : Nat) → Outcome Nat
served-from made has = select (λ _ b → b) has (gather (λ _ b → b) made 0 [] [] two-deep)

a-short-record : (served-from 1 1 ≡ outcome (7 ∷ []) cut) × (served-from 2 2 ≡ outcome (5 ∷ 6 ∷ 7 ∷ []) exhausted) × (served-from 2 1 ≡ outcome (7 ∷ []) cut) × (served-from 1 2 ≡ outcome (7 ∷ []) exhausted)
a-short-record = refl , refl , refl , refl

-- So the second success has a record of its own here, though no name separates the two.
more-left : pairs-with by-reading 9 3 [] (choice a (choice k₁ (ret 0) fail) (ret 1)) two-deep _,_
          ≡ (outcome ((0 , 7) ∷ (1 , 5) ∷ (1 , 6) ∷ (1 , 7) ∷ []) cut , 2)
more-left = refl

-- The other way round one is enough, and the cut is still told.
less-left : pairs-with by-reading 9 3 [] (choice a (ret 1) (choice k₁ (ret 0) fail)) two-deep _,_
          ≡ (outcome ((1 , 5) ∷ (1 , 6) ∷ (1 , 7) ∷ (0 , 7) ∷ []) cut , 1)
less-left = refl

-- A name that isn't decided is an answer too. The record of 0 has both sides of k₁, and 1 has only one.
not-decided : pairs-with by-reading 9 9 [] (choice a (ret 0) (choice k₁ (ret 1) fail)) second _,_ ≡ (outcome ((0 , 10) ∷ (0 , 11) ∷ (0 , 12) ∷ (1 , 10) ∷ (1 , 11) ∷ []) exhausted , 2)
not-decided = refl

-- A decision of the caller is a part of the history.
decided-before : pairs-with by-reading 9 9 ((k₁ , true) ∷ []) both-orders second _,_ ≡ (outcome ((2 , 12) ∷ (4 , 12) ∷ (5 , 12) ∷ []) exhausted , 1)
decided-before = refl
