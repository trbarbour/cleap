{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36L, what computes, third part: CA34S's client and CA35K's queue on a ledger with one entry for each triple. Nothing of the
-- client is changed. All that it reads, limits, questions and the test whether a question is worth a solve, is read from `seen`, and
-- all that it writes goes through `put-answer`.
--   `by-six` is CA35K's rule for the queue, used for the client's own triples too. It is here to compare with (Right.agda).

module CA36L.Client where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import CA29D.Forest using (Family ; at)
open import CA30R.Ledger using (Ledger ; fresh)
open import CA30R.Spend using (pair ; triple)
open import CA31P.Hints using (Hints)
open import CA31R.Tight using (Step)
open import CA32D.Many using (Choice)
open import CA32E.Ready using (with-zeros)
open import CA32P.Escape using (Order ; other-orders)
open import CA33F.Tail using (Known ; known ; ledger ; beyond ; Asked ; plain ; wanted ; promised ; since-look)
open import CA34S.Certificate using (Certificate ; certificate ; up-to-date ; module Stopping)
open import CA35K.Beside using (module Two)
open import CA35K.Record using (store ; all-orders ; module Keep)
open import CA36L.Entries

private variable
  n : Nat

module Answers {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) where

  count : Order n → Nat
  count (a , b , c) = number (meet (meet (at xs a) (at xs b)) (at xs c))

  put-answer : Slim n → Asked n → Slim n
  put-answer s (plain (pair a b))     = answer-pair s a b (number (meet (at xs a) (at xs b)))
  put-answer s (plain (triple a b c)) = answer-triple s (a , b , c) (count (a , b , c)) (rest s) (since s)
  put-answer s (wanted r k a b c)     = with-count (count (a , b , c))
    where
    with-count : Nat → Slim _
    with-count v = answer-triple s (a , b , c) v (promised (rest s) r - (v - k)) (since-look r)

  by-six : Known n → Asked n → Known n
  by-six t q@(plain _)        = Keep.keep all-orders meet number xs ns t q
  by-six t (wanted r k a b c) = with-count (count (a , b , c))
    where
    with-count : Nat → Known _
    with-count v = known (store (ledger t) v ((a , b , c) ∷ other-orders a b c)) (promised (beyond t) r - (v - k)) (since-look r)

module _ (which : Choice n) (group : Nat) {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) (steps : List Step) (period : Maybe Nat) where
  open Answers meet number xs ns
  private
    module C = Stopping which group meet number xs ns steps period

    to-date : Known n → Certificate n → Known n × Certificate n
    to-date t c = t , up-to-date ns (ledger t) c

  module Six where

    keep-six : Known n × Certificate n → Asked n → Known n × Certificate n
    keep-six (t , c) q = to-date (by-six t q) c

    open Two C.ask-with C.bounds-with C.questions-with C.last-with period keep-six keep-six public

    start : Hints n → State
    start zs = by (with-zeros zs (fresh ns))
      where
      by : Ledger n → State
      by t = alone (opened steps (known t 0 0 , certificate ns t))

  module One where

    Kept : Set
    Kept = Slim n × Certificate n

    as-known : Kept → Known n × Certificate n
    as-known (s , c) = seen s , c

    keep-one : Kept → Asked n → Kept
    keep-one (s , c) q = by (put-answer s q)
      where
      by : Slim n → Kept
      by s = s , up-to-date ns (ledger (seen s)) c

    open Two (λ s → C.ask-with (as-known s)) (λ s → C.bounds-with (as-known s)) (λ r s → C.questions-with r (as-known s)) (λ s → C.last-with (as-known s)) period keep-one keep-one public

    -- From any ledger with one entry for each triple, such as an imported one
    start-from : Slim n → State
    start-from s = alone (opened steps (s , certificate ns (ledger (seen s))))

    start : Hints n → State
    start zs = start-from (slim (with-zeros zs (fresh ns)) [] 0 0)
