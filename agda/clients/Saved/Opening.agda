{-# OPTIONS --safe --cubical-compatible #-}

-- Saved searches, for clients. A client describes its queries once (`Queries`). It begins a
-- search or opens a text, sends events to it (CA22M.Client), and can store its text
-- whenever it has reached its number.
--
-- A running search belongs to its query by its type, and carries its first limit. So a
-- client can't store it for another query, or without its first limit.
--
-- An opened text is not checked yet: `allow` makes the transitions again, in calls of the
-- size that the client chooses. A number that the search doesn't have is refused then.
module Saved.Opening where

open import Kics.Base
open import Kics.Runtime using (Tree)
open import CA11J.RoundsStores using (Keeping)
open import CA22B.Text using (Symbol)
open import CA22M.Client using (Client; checking; ready; refused; Event; Shown; Step; _then_; from-number; step)
open import Saved.Header using (Owner; owner; save; First; Refusal; Admitted; refused; admitted; admit)
open import Saved.Print using (Print; number-of-print)

-- Several kinds of queries with one type of answers can be together, each with its own
-- number in front. `back` is a proof, so no two queries have the same numbers. The print
-- is that of `numbers` and `tree`: write `print-it`.
record Queries : Set₁ where
  field
    Query   : Set
    Answer  : Set
    numbers : Query → List Nat
    query   : List Nat → Maybe Query
    back    : (q : Query) → query (numbers q) ≡ just q
    tree    : Query → Tree Answer
    print   : Print numbers tree

module _ (Q : Queries) where
  open Queries Q

  owner-of : Query → Owner
  owner-of q = owner (number-of-print print) (numbers q)

  data Running (q : Query) : Set where
    _with-first_ : Client Answer → (first : Nat) → Running q

  -- Not a record, for the reason given at CA22M.Client.Step.
  data Stepped (q : Query) : Set where
    _and_ : Shown Answer → Running q → Stepped q

  data Opened (q : Query) : Set where
    refused : Refusal → Opened q
    opened  : Running q → Opened q

  from-the-start : (q : Query) (first : Nat) → Keeping → Running q
  from-the-start q first h = from-number tree first q h 0 with-first first

  handle : {q : Query} → Event → Running q → Stepped q
  handle {q} e (c with-first first) = by (step tree first q e c)
    where
    by : Step Answer → Stepped q
    by (shown then c) = shown and (c with-first first)

  -- Nothing while a number is being checked, and nothing if it was refused.
  text-of : {q : Query} → Running q → Maybe (List Symbol)
  text-of {q} (ready _ T _      with-first first) = just (save (owner-of q) first T)
  text-of     (checking _ _ _ _ with-first _)     = nothing
  text-of     (refused          with-first _)     = nothing

  open-text : (limit : Nat) → First → (q : Query) → Keeping → List Symbol → Opened q
  open-text limit w q h text = by (admit limit w (owner-of q) text)
    where
    by : Admitted → Opened q
    by (refused r)          = refused r
    by (admitted first T) = opened (from-number tree first q h T with-first first)
