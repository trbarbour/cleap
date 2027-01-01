{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38H, a view of pairs and triples of blocks that are known to share nothing. It can only be read. Blocks are named by their places in the family,
-- the oldest one 0, as in CA38G. A view says nothing else: where it has no entry, or where an answer was positive, it has nothing to say, and then the
-- direct count has to solve.
--
-- It is made in one of two ways:
--   `from-ledger`   from CA30R's ledger that an earlier client left. Each pair with a high number 0, and each solved triple with the number 0
--   `from-answers`  from a list of answers from elsewhere. An answer 0 is dropped if the same blocks also have another answer in the list
-- In both an entry is found in every order of its blocks.
module CA38H.View where

open import Kics.Base
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose)
open import CA13H.Language using (Var)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger using (Ledger ; Cell ; high ; thirds)
open import CA38G.Labels using (Tag ; own ; made) renaming (at to has)

private variable
  A X Y : Set
  m n : Nat

------------------------------------------------------------------------
-- 1. Places

place-of : Var n → Nat
place-of {suc n} (inl _) = n
place-of {suc n} (inr i) = place-of i

equal : Nat → Nat → Bool
equal i k = (i ≤ᵇ k) && (k ≤ᵇ i)

-- From the newest one on
at-place : Nat → Family X n → Maybe X
at-place {n = zero}  i _        = nothing
at-place {n = suc n} i (xs , x) = choose (equal i n) (just x) (at-place i xs)

change-at : Nat → (X → X) → Family X n → Family X n
change-at {n = zero}  i f _        = tt
change-at {n = suc n} i f (xs , x) = choose (equal i n) (xs , f x) (change-at i f xs , x)

------------------------------------------------------------------------
-- 2. The view

-- What is known of two blocks: whether they share nothing, and with which third one they share nothing
record Nothing : Set where
  constructor nothing-in
  field
    both : Bool
    with-third : List Nat
open Nothing public

View : Nat → Set
View n = Family (Family Nothing n) n

all-of : X → Family X m
all-of {m = zero}  x = tt
all-of {m = suc m} x = all-of x , x

blank : View n
blank = all-of (all-of (nothing-in false []))

row-cell : Nat → Maybe (Family Nothing n) → Maybe Nothing
row-cell k nothing  = nothing
row-cell k (just r) = at-place k r

cell-at : View n → (i k : Nat) → Maybe Nothing
cell-at V i k = row-cell k (at-place i V)

change-pair : (i k : Nat) → (Nothing → Nothing) → View n → View n
change-pair i k f = change-at i (change-at k f)

data Blocks : Set where
  two   : (a b : Nat) → Blocks
  three : (a b c : Nat) → Blocks

add-pair : Nothing → Nothing
add-pair c = nothing-in true (with-third c)

add-third : Nat → Nothing → Nothing
add-third a c = nothing-in (both c) (a ∷ with-third c)

-- These blocks share nothing.
add : Blocks → View n → View n
add (two a b)     V = change-pair a b add-pair (change-pair b a add-pair V)
add (three a b c) V = third a b c (third b a c (third c a b V))
  where
  third : Nat → Nat → Nat → View _ → View _
  third x y z V = change-pair y z (add-third x) (change-pair z y (add-third x) V)

add-all : List Blocks → View n → View n
add-all []       V = V
add-all (q ∷ qs) V = add q (add-all qs V)

-- Is this known: the blocks of the first member share nothing with the own block of the other one? `p` is what both were made from and the first one's own
-- block. So each pair with a block of p has been solved already, and only the two own blocks can have something new to say, alone or with a third one of p.
any-of : List Nat → Tag → Bool
any-of []       p = false
any-of (x ∷ xs) p = has x (made p) || any-of xs p

told-by : Maybe Nothing → Tag → Bool
told-by nothing  p = false
told-by (just c) p = both c || any-of (with-third c) p

apart : View n → Tag → Tag → Bool
apart V p q = told-by (cell-at V (own p) (own q)) p

------------------------------------------------------------------------
-- 3. From a ledger

is-zero : Nat → Bool
is-zero zero    = true
is-zero (suc _) = false

zero-thirds : (b c : Nat) → List (Var n × Nat) → List Blocks
zero-thirds b c []             = []
zero-thirds b c ((a , v) ∷ ts) = choose (is-zero v) (three (place-of a) b c ∷ zero-thirds b c ts) (zero-thirds b c ts)

-- Of the rows and cells up to some place. The place of the last one is how many there are before it.
row-zeros : (b : Nat) → Family (Cell n) m → List Blocks
row-zeros {m = zero}  b _        = []
row-zeros {m = suc m} b (cs , c) = zero-thirds b m (thirds c) ++ row-zeros b cs

all-zeros : Family (Family (Cell n) n) m → List Blocks
all-zeros {m = zero}  _            = []
all-zeros {n} {suc m} (rows , row) = row-zeros {n} {n} m row ++ all-zeros rows

zero-triples : Ledger n → List Blocks
zero-triples t = all-zeros t

pairs-view : Ledger n → View n
pairs-view = each (each λ c → nothing-in (is-zero (high c)) [])

from-ledger : Ledger n → View n
from-ledger t = add-all (zero-triples t) (pairs-view t)

------------------------------------------------------------------------
-- 4. From answers

Answer : Set
Answer = Blocks × Nat

one-of : Nat → Blocks → Bool
one-of x (two a b)     = equal x a || equal x b
one-of x (three a b c) = equal x a || (equal x b || equal x c)

inside : Blocks → Blocks → Bool
inside (two a b)     q = one-of a q && one-of b q
inside (three a b c) q = one-of a q && (one-of b q && one-of c q)

same-blocks : Blocks → Blocks → Bool
same-blocks p q = inside p q && inside q p

-- Is there another number for the same blocks?
denied : Blocks → List Answer → Bool
denied q []             = false
denied q ((p , k) ∷ es) = choose (is-zero k) false (same-blocks q p) || denied q es

kept-zeros : (all rest : List Answer) → List Blocks
kept-zeros es []             = []
kept-zeros es ((q , k) ∷ rs) = choose (is-zero k && choose (denied q es) false true) (q ∷ kept-zeros es rs) (kept-zeros es rs)

from-answers : List Answer → View n
from-answers es = add-all (kept-zeros es es) blank
