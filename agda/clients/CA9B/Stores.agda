{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA9B. The stores. Lists, tables and rows are defined each by itself: none
-- mentions another, a conversion, or a law. The laws are in CA9B.Laws and
-- CA9B.Normal, so that a program that runs the stores compiles no proof.
module CA9B.Stores where

open import Kics.Base
open import CA9B.Keys
open import CA9B.Contract

------------------------------------------------------------------------
-- Association lists. The first match counts, and a new binding goes to the front,
-- so an old binding of its key stays behind it, hidden.

Bindings : Set → Set → Set
Bindings K V = List (K × V)

find : {K V : Set} → Decides K → Bindings K V → K → Maybe V
find _≟_ []            k = nothing
find _≟_ ((j , v) ∷ s) k = pick (j ≟ k) (just v) (find _≟_ s k)

lists : {K : Set} → Decides K → (V : Set) → Store K V
lists {K} _≟_ V = record
  { State  = Bindings K V
  ; empty  = []
  ; lookup = find _≟_
  ; update = λ k v s → (k , v) ∷ s
  }

------------------------------------------------------------------------
-- Tables of optional values, as functions

Table : Set → Set → Set
Table K V = K → Maybe V

tables : {K : Set} → Decides K → (V : Set) → Store K V
tables {K} _≟_ V = record
  { State  = Table K V
  ; empty  = λ _ → nothing
  ; lookup = λ t → t
  ; update = λ k v t j → pick (k ≟ j) (just v) (t j)
  }

------------------------------------------------------------------------
-- The same tables written out: one cell for each key of a list. An update
-- overwrites its cell, so the state never grows.

Row : {K : Set} → Set → List K → Set
Row V []       = ⊤
Row V (_ ∷ ks) = Maybe V × Row V ks

blank : {K V : Set} (ks : List K) → Row V ks
blank []       = tt
blank (_ ∷ ks) = nothing , blank ks

cell : {K V : Set} → Decides K → (ks : List K) → Row V ks → K → Maybe V
cell _≟_ []       _       j = nothing
cell _≟_ (k ∷ ks) (m , r) j = pick (k ≟ j) m (cell _≟_ ks r j)

overwrite : {K V : Set} → Decides K → (ks : List K) → K → V → Row V ks → Row V ks
overwrite _≟_ []       j v _       = tt
overwrite _≟_ (k ∷ ks) j v (m , r) = pick (k ≟ j) (just v , r) (m , overwrite _≟_ ks j v r)

rows : {K : Set} → Decides K → List K → (V : Set) → Store K V
rows _≟_ ks V = record
  { State  = Row V ks
  ; empty  = blank ks
  ; lookup = cell _≟_ ks
  ; update = overwrite _≟_ ks
  }

------------------------------------------------------------------------
-- Lists in normal form: the present entries of a table in the order of a list of
-- keys. This store uses the definitions of the first two.

present : {K V : Set} → K → Maybe V → Bindings K V → Bindings K V
present k nothing  s = s
present k (just v) s = (k , v) ∷ s

entries : {K V : Set} → List K → Table K V → Bindings K V
entries []       t = []
entries (k ∷ ks) t = present k (t k) (entries ks t)

normals : {K : Set} → Decides K → List K → (V : Set) → Store K V
normals _≟_ ks V = record
  { State  = Bindings _ V
  ; empty  = []
  ; lookup = find _≟_
  ; update = λ k v s → entries ks (find _≟_ ((k , v) ∷ s))
  }

------------------------------------------------------------------------
-- A faulty store: a new binding goes behind the others, where an old binding of
-- its key still hides it. It breaks one law (CA9B.Controls).

appending : {K : Set} → Decides K → (V : Set) → Store K V
appending _≟_ V = record (lists _≟_ V) { update = λ k v s → s ++ (k , v) ∷ [] }
