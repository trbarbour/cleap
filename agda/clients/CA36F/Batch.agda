{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36F, what computes: how many tuples four blocks share, for a list of such requests at once. Requests with three blocks in
-- common are put into one group. CA35F solves these three once, and restricts each fourth block to what is kept of them.
--   The plan says which groups there are, and is checked nowhere: its answers are kept under the four blocks that they are really about. A
-- request without an answer gets a fresh join. So a bad plan costs time, and changes no reply (Right.agda).
--   Only one solved triple is alive at a time. Each number is worked out before the next one is begun, and before the next group.
module CA36F.Batch where

open import Kics.Base
open import Kics.Runtime using (ID)
open import CA13D.Arithmetic using (choose ; _≤ᵇ_)
open import CA13H.Language using (Var)
open import CA15C.Finite using (size)
open import CA19G.Index using (Index ; none ; node ; insert ; find)
open import CA27F.Union using (Block ; joint ; tuples)
open import CA29D.Forest using (Family ; at)
open import CA35D.Triples public using (Four ; four)
open import CA35F.Solved using (Solved ; solve-block ; with-solved)
open import CA35R.Quadruples public using (together)

private variable
  A B : Set
  j n : Nat

------------------------------------------------------------------------
-- 1. Four members in one order, the oldest first, and keys for them

younger : Var n → Var n → Bool
younger {suc n} (inl _) (inl _) = false
younger {suc n} (inl _) (inr _) = true
younger {suc n} (inr _) (inl _) = false
younger {suc n} (inr a) (inr b) = younger a b

-- Five steps that swap two members if need be
by-13 by-24 by-12 by-34 by-23 : Four n → Four n
by-13 (four a b c e) = choose (younger a c) (four c b a e) (four a b c e)
by-24 (four a b c e) = choose (younger b e) (four a e c b) (four a b c e)
by-12 (four a b c e) = choose (younger a b) (four b a c e) (four a b c e)
by-34 (four a b c e) = choose (younger c e) (four a b e c) (four a b c e)
by-23 (four a b c e) = choose (younger b c) (four a c b e) (four a b c e)

tidy : Four n → Four n
tidy f = by-23 (by-34 (by-12 (by-24 (by-13 f))))

-- So many bits as the member's place, and one more
code : Var n → ID → ID
code {suc n} (inl _) is = false ∷ is
code {suc n} (inr x) is = true ∷ code x is

first-three all-four : Four n → ID
first-three (four a b c _) = code a (code b (code c []))
all-four    (four a b c e) = code a (code b (code c (code e [])))

------------------------------------------------------------------------
-- 2. Plans. In a group each member is written with the common three first.

Plan : Nat → Set
Plan n = List (List (Four n))

each-of : (A → B) → List A → List B
each-of f []       = []
each-of f (x ∷ xs) = f x ∷ each-of f xs

entries : Index A → List (List A) → List (List A)
entries none               xss = xss
entries (node []       l r) xss = entries l (entries r xss)
entries (node (x ∷ xs) l r) xss = (x ∷ xs) ∷ entries l (entries r xss)

by-triple : List (Four n) → Index (Four n)
by-triple []       = none
by-triple (f ∷ fs) = insert (first-three f) f (by-triple fs)

grouped : List (Four n) → Plan n
grouped fs = entries (by-triple fs) []

-- The three oldest members of each request
by-prefix : List (Four n) → Plan n
by-prefix fs = grouped (each-of tidy fs)

-- The four ways to write a request
ways : Four n → List (Four n)
ways (four a b c e) = four a b c e ∷ four a b e c ∷ four a c e b ∷ four b c e a ∷ []

all-ways : List (Four n) → List (Four n)
all-ways []       = []
all-ways (f ∷ fs) = ways f ++ all-ways fs

-- The way whose three come in the most requests, the first one of these
more-often : Index (Four n) → Nat → Four n → List (Four n) → Four n
more-often t k f []       = f
more-often t k f (g ∷ gs) = by (size (find (first-three g) t))
  where
  by : Nat → Four _
  by l = choose (l ≤ᵇ k) (more-often t k f gs) (more-often t l g gs)

best : Index (Four n) → Four n → Four n
best t f = more-often t 0 f (ways f)

by-frequency : List (Four n) → Plan n
by-frequency fs = by (each-of tidy fs)
  where
  by : List (Four _) → Plan _
  by gs = with-index (by-triple (all-ways gs))
    where
    with-index : Index (Four _) → Plan _
    with-index t = grouped (each-of (best t) gs)

-- A group of one saves nothing. Without it the request gets its fresh join.
without-single : Plan n → Plan n
without-single []                  = []
without-single ([] ∷ gs)           = without-single gs
without-single ((_ ∷ []) ∷ gs)     = without-single gs
without-single (g@(_ ∷ _ ∷ _) ∷ gs) = g ∷ without-single gs

------------------------------------------------------------------------
-- 3. The answers

Table : Set
Table = Index Nat

-- The value is worked out first, and then the rest goes on.
forced : Nat → (Nat → A) → A
forced zero    f = f zero
forced (suc v) f = f (suc v)

ready : Table → (Table → A) → A
ready none          f = f none
ready (node vs l r) f = f (node vs l r)

module _ (as : Family (Block j) n) where

  fresh : Four n → Nat
  fresh f = tuples (together as f)

  fresh-all : List (Four n) → List Nat
  fresh-all = each-of fresh

  -- The members of a group with the solved triple x, y, z. What is known already isn't asked again.
  along    : (x y z : Var n) → Maybe (Solved j) → List (Four n) → Table → Table
  if-new   : (x y z w : Var n) → Maybe (Solved j) → List (Four n) → Table → (key : ID) → List Nat → Table
  along x y z S []                 t = t
  along x y z S (four _ _ _ w ∷ ms) t = by (all-four (tidy (four x y z w)))
    where
    by : ID → Table
    by key = if-new x y z w S ms t key (find key t)
  if-new x y z w S ms t key (_ ∷ _) = along x y z S ms t
  if-new x y z w S ms t key []      = forced (with-solved S (at as w)) λ v → along x y z S ms (insert key v t)

  solved-in : Plan n → Table → Table
  solved-in []                          t = t
  solved-in ([] ∷ gs)                   t = solved-in gs t
  solved-in (ms@(four x y z _ ∷ _) ∷ gs) t = ready (along x y z (solve-block (joint (joint (at as x) (at as y)) (at as z))) ms t) (solved-in gs)

  or-fresh : Four n → List Nat → Nat
  or-fresh f []      = fresh f
  or-fresh f (v ∷ _) = v

  -- The replies in the order of the requests
  batch : Plan n → List (Four n) → List Nat
  batch p = from (solved-in p none)
    where
    from : Table → List (Four n) → List Nat
    from t = each-of λ f → or-fresh f (find (all-four (tidy f)) t)
