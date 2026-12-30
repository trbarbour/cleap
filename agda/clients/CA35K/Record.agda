{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35K: how an answer from the queue is written into the ledger. CA30R's ledger keeps a solved triple under one order of
-- its members. Whether a question still tells something is asked for all orders, and so is the number in the end. But the limits look under
-- one order only, which depends on their plan. CA34S's client asks in an order that fits its limits. A queue doesn't know that order. If
-- its answer is kept under the queue's order alone, nobody pays for the triple again, and the limits may never see it (Controls.agda).
-- So here the answer can be kept under all six orders. That needs no further solve.

module CA35K.Record where

open import Kics.Base
open import Kics.Bag using (Discrete ; trans ; subst)
open import CA13H.Language using (Var ; _⇔_)
open import CA15C.Finite using (size)
open import CA28P.Lists using (Listing)
open import CA29D.Forest using (Family ; at)
open import CA30E.Grow using (each)
open import CA30R.Ledger
open import CA30R.Spend using (Question ; pair ; triple ; module Solve)
open import CA31E.Once using (Has ; has-now ; has-still)
open import CA32P.Four using () renaming (module General to Numbers)
open import CA32P.Escape using (Order ; other-orders)
open import CA33F.Tail using (Known ; ledger ; beyond ; asked ; Asked ; plain ; wanted ; question ; module Answer) renaming (known to with-counts)

private variable
  n : Nat

data Kept-under : Set where
  one-order all-orders : Kept-under

store : Ledger n → Nat → List (Order n) → Ledger n
store t v []                   = t
store t v ((a , b , c) ∷ os) = store (triple-solved t a b c v) v os

-- The queue holds plain questions. A pair is in both cells anyway.
module Keep (how : Kept-under) {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) where
  open Answer meet number xs ns using (learn)

  keep : Known n → Asked n → Known n
  keep t q = by how q
    where
    by : Kept-under → Asked _ → Known _
    by one-order  q                      = learn t q
    by all-orders q@(plain (pair _ _))   = learn t q
    by all-orders (plain (triple a b c)) = with-counts (store (ledger t) (number (meet (meet (at xs a) (at xs b)) (at xs c))) ((a , b , c) ∷ other-orders a b c)) (beyond t) (asked t)
    by all-orders q@(wanted _ _ _ _ _)   = learn t q

------------------------------------------------------------------------
-- What has its answer keeps it, and a triple has one after it is stored, whatever the number is.
-- (CA31E's two facts, for a solver that finds v for any triple)
store-keeps : (ns : Family Nat n) (t : Ledger n) (v : Nat) (os : List (Order n)) (p : Question n) → Has t p → Has (store t v os) p
store-keeps ns t v []                 p h = h
store-keeps ns t v ((a , b , c) ∷ os) p h = store-keeps ns (triple-solved t a b c v) v os p (has-still (λ _ _ → v) (λ x → x) ns ns t (triple a b c) p h)

store-has : (ns : Family Nat n) (t : Ledger n) (v : Nat) (a b c : Var n) (os : List (Order n)) → Has (store t v ((a , b , c) ∷ os)) (triple a b c)
store-has ns t v a b c os = store-keeps ns (triple-solved t a b c v) v os (triple a b c) (has-now (λ _ _ → v) (λ x → x) ns ns t (triple a b c))

module _ (how : Kept-under) {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) where
  open Answer meet number xs ns using (learn)
  open Keep how meet number xs ns

  private
    learn-has : (t : Known n) (q : Asked n) → Has (ledger (learn t q)) (question q)
    learn-has t q@(plain r)            = has-now meet number xs ns (ledger t) r
    learn-has t q@(wanted _ _ a b c) = has-now meet number xs ns (ledger t) (triple a b c)

    learn-keeps : (t : Known n) (q : Asked n) (p : Question n) → Has (ledger t) p → Has (ledger (learn t q)) p
    learn-keeps t q@(plain r)            = has-still meet number xs ns (ledger t) r
    learn-keeps t q@(wanted _ _ a b c) = has-still meet number xs ns (ledger t) (triple a b c)

  keep-has : (t : Known n) (q : Asked n) → Has (ledger (keep t q)) (question q)
  keep-has t q = by how q
    where
    by : (how : Kept-under) (q : Asked n) → Has (ledger (Keep.keep how meet number xs ns t q)) (question q)
    by one-order  q                      = learn-has t q
    by all-orders q@(plain (pair _ _))   = learn-has t q
    by all-orders (plain (triple a b c)) = store-has ns (ledger t) _ a b c (other-orders a b c)
    by all-orders q@(wanted _ _ _ _ _)   = learn-has t q

  keep-keeps : (t : Known n) (q : Asked n) (p : Question n) → Has (ledger t) p → Has (ledger (keep t q)) p
  keep-keeps t q p = by how q
    where
    by : (how : Kept-under) (q : Asked n) → Has (ledger t) p → Has (ledger (Keep.keep how meet number xs ns t q)) p
    by one-order  q                      = learn-keeps t q p
    by all-orders q@(plain (pair _ _))   = learn-keeps t q p
    by all-orders (plain (triple a b c)) = store-keeps ns (ledger t) _ ((a , b , c) ∷ other-orders a b c) p
    by all-orders q@(wanted _ _ _ _ _)   = learn-keeps t q p

------------------------------------------------------------------------
-- Keeping it under other orders is like solving it again in these orders, because the number is the same. So what is
-- true for each solve is true for this too.

module Around {A X : Set} (d : Discrete A) (Shows : X → A → Set) (listed : (x : X) → Σ (List A) (Listing d (Shows x)))
              (meet : X → X → X) (meet-exact : (x y : X) (a : A) → Shows (meet x y) a ⇔ (Shows x a × Shows y a))
              (number : X → Nat) (number-right : (x : X) (xs : List A) → Listing d (Shows x) xs → size xs ≡ number x) where
  open Numbers d Shows listed meet meet-exact number number-right using (same-number)

  private
    first-turned : (x y z : X) → number (meet (meet x y) z) ≡ number (meet (meet y x) z)
    first-turned x y z = same-number (meet (meet x y) z) (meet (meet y x) z) λ v → turn x y v , turn y x v
      where
      turn : (x y : X) (v : A) → Shows (meet (meet x y) z) v → Shows (meet (meet y x) z) v
      turn x y v s = let s′ , r = fst (meet-exact (meet x y) z v) s ; p , q = fst (meet-exact x y v) s′ in snd (meet-exact (meet y x) z v) (snd (meet-exact y x v) (q , p) , r)

    last-turned : (x y z : X) → number (meet (meet x y) z) ≡ number (meet (meet x z) y)
    last-turned x y z = same-number (meet (meet x y) z) (meet (meet x z) y) λ v → turn y z v , turn z y v
      where
      turn : (y z : X) (v : A) → Shows (meet (meet x y) z) v → Shows (meet (meet x z) y) v
      turn y z v s = let s′ , r = fst (meet-exact (meet x y) z v) s ; p , q = fst (meet-exact x y v) s′ in snd (meet-exact (meet x z) y v) (snd (meet-exact x z v) (p , r) , q)

  module _ (how : Kept-under) (xs : Family X n) (P : Ledger n → Set) where
    private
      N = each number xs
    open Keep how meet number xs N
    open Solve meet number xs N using (solved)

    module _ (kept : (t : Ledger n) (q : Question n) → P t → P (solved t q)) where
      private
        of : Order n → Nat
        of (a , b , c) = number (meet (meet (at xs a) (at xs b)) (at xs c))

        All-are : Nat → List (Order n) → Set
        All-are v []       = ⊤
        All-are v (o ∷ os) = (of o ≡ v) × All-are v os

        stores : (t : Ledger n) (v : Nat) (os : List (Order n)) → All-are v os → P t → P (store t v os)
        stores t v []                 _        p = p
        stores t v ((a , b , c) ∷ os) (e , es) p = stores (triple-solved t a b c v) v os es (subst (λ v → P (triple-solved t a b c v)) e (kept t (triple a b c) p))

        learnt : (t : Known n) (q : Asked n) → P (ledger t) → P (ledger (Answer.learn meet number xs N t q))
        learnt t (plain r)            = kept (ledger t) r
        learnt t (wanted _ _ a b c) = kept (ledger t) (triple a b c)

      each-answer : (t : Known n) (q : Asked n) → P (ledger t) → P (ledger (keep t q))
      each-answer t q = by how q
        where
        by : (how : Kept-under) (q : Asked n) → P (ledger t) → P (ledger (Keep.keep how meet number xs N t q))
        by one-order  q                      = learnt t q
        by all-orders q@(plain (pair _ _))   = learnt t q
        by all-orders q@(wanted _ _ _ _ _)   = learnt t q
        by all-orders (plain (triple a b c)) = stores (ledger t) (of (a , b , c)) ((a , b , c) ∷ other-orders a b c)
          (refl , last-turned x z y , bac , bca , cab , trans (first-turned z y x) bca , tt)
          where
          x = at xs a
          y = at xs b
          z = at xs c
          bac = first-turned y x z
          bca = trans (last-turned y z x) bac
          cab = trans (first-turned z x y) (last-turned x z y)
