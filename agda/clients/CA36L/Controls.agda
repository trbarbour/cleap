{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36L, closed cases with numbers written by hand. The families are those of CA35K and CA35D. Each member is written as its place, the oldest one
-- as 0, and an entry with its newest member first.
module CA36L.Controls where

open import Kics.Base
open import CA13H.Language using (Var)
open import CA15C.Finite using (size)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger using (Limits ; from-to ; Ledger ; fresh)
open import CA30R.Spend using (triple)
open import CA31P.Hints using (Hints)
open import CA31R.Tight using (upper-first)
open import CA32D.Many using (if-gaining)
open import CA32P.Escape using (Order)
open import CA32R.Controls using (between-rounds ; no-zeros)
open import CA33D.Controls using (planes)
open import CA33F.Tail using (Asked ; plain ; ledger ; every)
open import CA34K.Controls using (each-members)
open import CA35D.Controls using (four-times)
import CA35K.Controls as K
open import CA35K.Queue using (triples-of)
open import CA35K.Record using (store ; one-order)
open import CA35K.Right using (module Queued)
open import CA36L.Client
open import CA36L.Entries
open import CA36L.Import

private variable
  j n : Nat

place-of : Var n → Nat
place-of {suc zero}    _       = 0
place-of {suc (suc n)} (inl _) = suc n
place-of {suc (suc n)} (inr x) = place-of x

Entry : Set
Entry = List Nat × Nat

in-places : List (Told n) → List Entry
in-places []                       = []
in-places (((a , b , c) , v) ∷ es) = (place-of a ∷ place-of b ∷ place-of c ∷ [] , v) ∷ in-places es

------------------------------------------------------------------------
-- 1. The client with a queue

record Seen : Set where
  constructor seen-as
  field
    between : Limits
    back    : Nat
    solved  : List (List Nat)  -- by both, the earliest first
    kept    : List Entry       -- the latest first
    six-are : Nat              -- how many entries CA35K's rule would keep

module With (as : Family (Block j) n) where
  open One if-gaining 0 joint tuples as (each tuples as) upper-first between-rounds public

  after-turns : List Turn → Seen
  after-turns ws = by (run ws (start no-zeros))
    where
    by : State → Seen
    by s = seen-as (best (client s)) (returned s) (each-members (paid s)) (in-places es) (size (stored-in (ledger (seen (fst (ledger-of (client s)))))))
      where
      es = entries (fst (ledger-of (client s)))

module H = With K.seven-rows
module R = With four-times
module P = With planes

-- CA35K's hidden answer. The queue pays the four triples in an order that the client's limits don't read. Under one order its answers were lost, and the
-- limits ended at 6 to 8. With one entry for each they are found, and the number is 7.
hidden-answer : H.after-turns (H.offer (every plain (triples-of K.its-group)) ∷ H.second 9 ∷ H.first 20 ∷ []) ≡
                seen-as (from-to 7 7) 19 ((1 ∷ 2 ∷ 3 ∷ []) ∷ (0 ∷ 1 ∷ 3 ∷ []) ∷ (0 ∷ 1 ∷ 2 ∷ []) ∷ (0 ∷ 2 ∷ 3 ∷ []) ∷ (2 ∷ 3 ∷ []) ∷ (1 ∷ 3 ∷ []) ∷ (0 ∷ 3 ∷ []) ∷ (1 ∷ 2 ∷ []) ∷ (0 ∷ 2 ∷ []) ∷ (0 ∷ 1 ∷ []) ∷ [])
                              ((3 ∷ 2 ∷ 0 ∷ [] , 2) ∷ (2 ∷ 1 ∷ 0 ∷ [] , 2) ∷ (3 ∷ 1 ∷ 0 ∷ [] , 1) ∷ (3 ∷ 2 ∷ 1 ∷ [] , 1) ∷ []) 24
hidden-answer = refl

every-order : Var n → Var n → Var n → List (Order n)
every-order a b c = (a , b , c) ∷ (b , c , a) ∷ (c , a , b) ∷ (c , b , a) ∷ (b , a , c) ∷ (a , c , b) ∷ []

asks : Order n → Asked n
asks (a , b , c) = plain (triple a b c)

b₀ b₁ b₂ b₃ : Var 4
b₃ = inl tt
b₂ = inr (inl tt)
b₁ = inr (inr (inl tt))
b₀ = inr (inr (inr (inl tt)))

-- One triple in all six orders. The first is paid, and the others are read in vain: five solves come back.
six-orders : P.after-turns (P.offer (every asks (every-order K.p₀ K.p₃ K.p₅)) ∷ P.second 6 ∷ []) ≡ seen-as (from-to 16 96) 5 ((0 ∷ 3 ∷ 5 ∷ []) ∷ []) ((5 ∷ 3 ∷ 0 ∷ [] , 1) ∷ []) 6
six-orders = refl

-- The same block four times. Triples of different members have an entry each, although they show the same. The third is the first one again.
same-block : R.after-turns (R.offer (every asks ((b₃ , b₂ , b₁) ∷ (b₀ , b₃ , b₂) ∷ (b₂ , b₃ , b₁) ∷ [])) ∷ R.second 5 ∷ []) ≡
             seen-as (from-to 2 8) 3 ((1 ∷ 2 ∷ 3 ∷ []) ∷ (0 ∷ 2 ∷ 3 ∷ []) ∷ []) ((3 ∷ 2 ∷ 0 ∷ [] , 2) ∷ (3 ∷ 2 ∷ 1 ∷ [] , 2) ∷ []) 12
same-block = refl

------------------------------------------------------------------------
-- 2. Older ledgers

data Shown : Set where
  taken     : List Entry → Shown
  not-taken : List Nat → (here there : Nat) → Shown

how-many : Shown → Nat
how-many (taken es)        = size es
how-many (not-taken _ _ _) = 0

shown : Imported n → Shown
shown (imported s)           = taken (in-places (entries s))
shown (refused (a , b , c) v w) = not-taken (place-of a ∷ place-of b ∷ place-of c ∷ []) v w

shown-now : Written n → Shown
shown-now (written s)            = taken (in-places (entries s))
shown-now (against (a , b , c) v w) = not-taken (place-of a ∷ place-of b ∷ place-of c ∷ []) v w

empty : Ledger 4
empty = fresh (each tuples K.seven-rows)

-- An older ledger: this count was stored under these orders.
with-these : List (Nat × List (Order 4)) → Ledger 4
with-these []             = empty
with-these ((v , os) ∷ ts) = store (with-these ts) v os

-- One order each, as CA30R and CA35K's first rule store them. The entries come in the order of the cells, not of the solves.
one-order-each : shown (import-ledger (with-these ((2 , (b₀ , b₃ , b₂) ∷ []) ∷ (1 , (b₂ , b₁ , b₃) ∷ []) ∷ [])) 0 0) ≡ taken ((3 ∷ 2 ∷ 0 ∷ [] , 2) ∷ (3 ∷ 2 ∷ 1 ∷ [] , 1) ∷ [])
one-order-each = refl

-- All six orders of one triple: one entry
six-into-one : shown (import-ledger (with-these ((2 , every-order b₀ b₃ b₂) ∷ [])) 0 0) ≡ taken ((3 ∷ 2 ∷ 0 ∷ [] , 2) ∷ [])
six-into-one = refl

-- The same triple with two counts, under two orders. The triple is named with both.
two-counts : shown (import-ledger (with-these ((2 , (b₀ , b₃ , b₂) ∷ []) ∷ (1 , (b₂ , b₀ , b₃) ∷ []) ∷ [])) 0 0) ≡ not-taken (3 ∷ 2 ∷ 0 ∷ []) 2 1
two-counts = refl

with-one : Slim 4
with-one = slim empty (file ((b₃ , b₂ , b₀) , 2) ∷ []) 0 0

written-again : shown-now (write with-one (b₀ , b₃ , b₂) 2) ≡ taken ((3 ∷ 2 ∷ 0 ∷ [] , 2) ∷ [])
written-again = refl

another-count : shown-now (write with-one (b₀ , b₃ , b₂) 1) ≡ not-taken (3 ∷ 2 ∷ 0 ∷ []) 1 2
another-count = refl

-- CA35K's client under one order, with the hidden answer. It ends at 6 to 8. Its ledger, imported, gives 7 at once, and no solve is paid for that.
module Old = Queued one-order if-gaining 0 joint tuples K.seven-rows (each tuples K.seven-rows) upper-first between-rounds

old-end : Old.State
old-end = Old.run (Old.all-of K.its-group ∷ Old.second 9 ∷ Old.first 20 ∷ []) (Old.alone (Old.C.start no-zeros))

continued : Imported 4 → Maybe Limits
continued (imported s)    = just (H.best (H.client (H.start-from s)))
continued (refused _ _ _) = nothing

found-after-import : (Old.best (Old.client old-end) ≡ from-to 6 8) × (continued (import-ledger (ledger (fst (Old.ledger-of (Old.client old-end)))) 0 0) ≡ just (from-to 7 7))
found-after-import = refl , refl
