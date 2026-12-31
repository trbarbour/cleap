{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36L, what computes, first part: a ledger with one entry for each solved triple, whatever the order of its members. CA35K
-- keeps such an answer under six orders, because the limits look under one that depends on their plan. Here it is kept once, under
-- its members in CA34K's order. Whoever reads the ledger gets it as CA30R's readers want it: the six are made again while a cell is read, and are never
-- kept.
--   The pairs stay where they are. What CA30R's cells would hold of the triples is in one list, the latest answer first.

module CA36L.Entries where

open import Kics.Base
open import Agda.Builtin.Nat using (_==_)
open import CA13D.Arithmetic using (choose)
open import CA13H.Language using (Var)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (same)
open import CA30R.Ledger using (Cell ; cell ; low ; high ; Ledger ; pair-solved)
open import CA30R.Spend using (triple)
open import CA32P.Escape using (Order)
open import CA33F.Tail using (Known ; known ; every)
open import CA34K.Key using (before)

private variable
  X Y : Set
  m n : Nat

------------------------------------------------------------------------
-- 1. The members in order

two : Var n → Var n → Var n × Var n
two b c = choose (before b c) (b , c) (c , b)

put : Var n → Var n × Var n → Order n
put a (b , c) = choose (before a b) (a , b , c) (b , two a c)

in-order : Order n → Order n
in-order (a , b , c) = put a (two b c)

------------------------------------------------------------------------
-- 2. Reading. An order (a , b , c) with its number is for the cell of b and c, as in CA30R, where a is the third member.

Told : Nat → Set
Told n = Order n × Nat

-- In the order in which CA35K would have stored them, the last one first
six : Told n → List (Told n) → List (Told n)
six ((a , b , c) , v) ts = ((c , b , a) , v) ∷ ((c , a , b) , v) ∷ ((b , c , a) , v) ∷ ((b , a , c) , v) ∷ ((a , c , b) , v) ∷ ((a , b , c) , v) ∷ ts

all-six : List (Told n) → List (Told n)
all-six []       = []
all-six (e ∷ es) = six e (all-six es)

-- What a row needs: for this b the member c, with the third one and the number.
in-row : Var n → List (Told n) → List (Var n × (Var n × Nat))
in-row x []                       = []
in-row x (((a , b , c) , v) ∷ ts) = choose (same x b) ((c , (a , v)) ∷ in-row x ts) (in-row x ts)

-- And of that what a cell needs
in-cell : Var n → List (Var n × (Var n × Nat)) → List (Var n × Nat)
in-cell y []             = []
in-cell y ((c , t) ∷ ts) = choose (same y c) (t ∷ in-cell y ts) (in-cell y ts)

with-place : (Var n → X → Y) → Family X n → Family Y n
with-place {n = zero}  f _        = tt
with-place {n = suc n} f (xs , x) = with-place (λ i → f (inr i)) xs , f (inl tt) x

read-cell : List (Var n × (Var n × Nat)) → Var n → Cell n → Cell n
read-cell row y c = cell (low c) (high c) (in-cell y row)

read-row : List (Var n × (Var n × Nat)) → Family (Cell n) n → Family (Cell n) n
read-row row = with-place (read-cell row)

-- The ledger, for all that CA30R's readers want to know
expanded : Ledger n → List (Told n) → Ledger n
expanded ps ts = with-place (λ x → read-row (in-row x ts)) ps

------------------------------------------------------------------------
-- 3. The same reading, as it runs. Names are compared in unary, and six entries are made for one. So `expanded` says what is
--    read, and here it is done with a number for each name, and with one look at each entry (Same.agda: `read-same`).

name-number : Var n → Nat
name-number {suc n} (inl _) = 0
name-number {suc n} (inr x) = suc (name-number x)

name-numbers : Order n → Nat × (Nat × Nat)
name-numbers (a , b , c) = name-number a , name-number b , name-number c

-- An entry with the numbers of its members. They can't be other ones.
record Filed (n : Nat) : Set where
  constructor filed
  field
    told    : Told n
    numbers : Nat × (Nat × Nat)
    right   : numbers ≡ name-numbers (fst told)
open Filed public

file : Told n → Filed n
file e = filed e (name-numbers (fst e)) refl

with-number : (Nat → X → Y) → Family X n → Family Y n
with-number {n = zero}  f _        = tt
with-number {n = suc n} f (xs , x) = with-number (λ k → f (suc k)) xs , f 0 x

also : Bool → X → List X → List X
also true  x xs = x ∷ xs
also false x xs = xs

-- What one entry gives to a row, if we know which of its members the row is for
for-row : Told n → Nat × (Nat × Nat) → (p q r : Bool) → List (Nat × (Var n × Nat)) → List (Nat × (Var n × Nat))
for-row _                 _             false false false rest = rest
for-row ((a , b , c) , v) (i , (j , k)) p     q     r     rest =
  also q (i , (c , v)) (also p (j , (c , v)) (also r (i , (b , v)) (also p (k , (b , v)) (also r (j , (a , v)) (also q (k , (a , v)) rest)))))

row-of : Nat → List (Filed n) → List (Nat × (Var n × Nat))
row-of x []                                = []
row-of x (filed e ks@(i , (j , k)) _ ∷ es) = for-row e ks (x == i) (x == j) (x == k) (row-of x es)

cell-of : Nat → List (Nat × (Var n × Nat)) → List (Var n × Nat)
cell-of y []             = []
cell-of y ((k , t) ∷ ts) = choose (y == k) (t ∷ cell-of y ts) (cell-of y ts)

quick-cell : List (Nat × (Var n × Nat)) → Nat → Cell n → Cell n
quick-cell row y c = cell (low c) (high c) (cell-of y row)

quick-row : List (Nat × (Var n × Nat)) → Family (Cell n) n → Family (Cell n) n
quick-row row = with-number (quick-cell row)

read-out : Ledger n → List (Filed n) → Ledger n
read-out ps es = with-number (λ x → quick-row (row-of x es)) ps

------------------------------------------------------------------------
-- 4. The ledger with one entry for each triple. The numbers `rest` and `since` are those of CA33F's `Known`.

record Slim (n : Nat) : Set where
  constructor slim
  field
    pairs  : Ledger n          -- no triple is in here
    stored : List (Filed n)    -- the latest first, each with its members in order
    rest   : Nat
    since  : Nat
open Slim public

entries : Slim n → List (Told n)
entries s = every told (stored s)

seen : Slim n → Known n
seen s = known (read-out (pairs s) (stored s)) (rest s) (since s)

-- An answer. That it is new is not tested here: whoever pays for a question has asked `worth` before.
answer-pair : Slim n → Var n → Var n → Nat → Slim n
answer-pair s a b v = slim (pair-solved (pairs s) a b v) (stored s) (rest s) (since s)

answer-triple : Slim n → Order n → Nat → (rest since : Nat) → Slim n
answer-triple s o v r i = slim (pairs s) (file (in-order o , v) ∷ stored s) r i
