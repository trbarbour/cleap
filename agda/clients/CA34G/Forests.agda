{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34G, the part that runs: limits for the mass of a union, where a tuple weighs the sum of CA33G's terms, by a forest for
-- each term. What blocks have in common is solved once for all terms and kept in a table: the masses of each two and of each
-- three blocks, a number for each term. Each entry is computed when it is first read. One forest is chosen for the added
-- numbers, and one for each term's own numbers, both by CA30E's way to the heaviest forest. The upper limit needs pairs
-- only. The lower limit also needs the triples along its forest, and another forest may ask for other triples.
module CA34G.Forests where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_)
open import CA13D.Arithmetic using (smaller)
open import CA13H.Language using (Var)
open import CA13H.Store using (Store ; solve)
open import CA24K.Classes using (as-row)
open import CA27F.Union using (Block ; names ; selected ; says ; joint)
open import CA29D.Forest using (Family ; Forest ; at)
open import CA30E.Best using (all-pairs)
open import CA30E.Grow using (Grown ; plan ; heaviest ; start ; between ; named ; each ; everyone)
open import CA30E.Plan using (Plan ; in-order ; forest-of)
open import CA30R.Ledger using (larger)
open import CA33G.Sum using (Terms ; products ; map ; added)

private variable
  B X : Set
  j m n : Nat

------------------------------------------------------------------------
-- 1. A table with an entry for each two and each three members

-- The newest member with each earlier one, and with each two earlier ones
Pairs Triples : Set → Nat → Set
Pairs X zero      = ⊤
Pairs X (suc n)   = Pairs X n × Family X n
Triples X zero    = ⊤
Triples X (suc n) = Triples X n × Pairs X n

record Table (X : Set) (n : Nat) : Set where
  constructor table
  field
    singles : Family X n
    pairs   : Pairs X n
    triples : Triples X n
open Table public

pairs-of : (B → B → X) → Family B n → Pairs X n
pairs-of {n = zero}  f _        = tt
pairs-of {n = suc n} f (bs , b) = pairs-of f bs , each (λ a → f a b) bs

triples-of : (B → B → B → X) → Family B n → Triples X n
triples-of {n = zero}  f _        = tt
triples-of {n = suc n} f (bs , b) = triples-of f bs , pairs-of (λ a c → f a c b) bs

-- In any order, and a member may be named twice.
pair-at : Family X n → Pairs X n → Var n → Var n → X
pair-at {n = suc n} (xs , x) (ps , row) (inl _) (inl _) = x
pair-at {n = suc n} (xs , x) (ps , row) (inl _) (inr b) = at row b
pair-at {n = suc n} (xs , x) (ps , row) (inr a) (inl _) = at row a
pair-at {n = suc n} (xs , x) (ps , row) (inr a) (inr b) = pair-at xs ps a b

triple-at : Family X n → Pairs X n → Triples X n → Var n → Var n → Var n → X
triple-at {n = suc n} (xs , x) (ps , row) (ts , rows) (inl _) (inl _) (inl _) = x
triple-at {n = suc n} (xs , x) (ps , row) (ts , rows) (inl _) (inl _) (inr c) = at row c
triple-at {n = suc n} (xs , x) (ps , row) (ts , rows) (inl _) (inr b) (inl _) = at row b
triple-at {n = suc n} (xs , x) (ps , row) (ts , rows) (inl _) (inr b) (inr c) = pair-at row rows b c
triple-at {n = suc n} (xs , x) (ps , row) (ts , rows) (inr a) (inl _) (inl _) = at row a
triple-at {n = suc n} (xs , x) (ps , row) (ts , rows) (inr a) (inl _) (inr c) = pair-at row rows a c
triple-at {n = suc n} (xs , x) (ps , row) (ts , rows) (inr a) (inr b) (inl _) = pair-at row rows a b
triple-at {n = suc n} (xs , x) (ps , row) (ts , rows) (inr a) (inr b) (inr c) = triple-at xs ps ts a b c

-- The mass of a block in each term. Its conditions are solved once.
masses : Terms j → Block j → List Nat
masses {j} Ps b = by (solve (names b) (says b))
  where
  by : Maybe (Store (names b)) → List Nat
  by nothing  = map (λ _ → 0) Ps
  by (just σ) = products (names b) j σ (as-row (names b) j (selected b)) Ps

measured : (Block j → X) → Family (Block j) n → Table X n
measured f as = table (each f as) (pairs-of (λ a b → f (joint a b)) as) (triples-of (λ a b c → f (joint (joint a b) c)) as)

------------------------------------------------------------------------
-- 2. The limits from the numbers of a table

record Numbers (n : Nat) : Set where
  constructor numbers
  field
    one   : Var n → Nat
    two   : Var n → Var n → Nat
    three : Var n → Var n → Var n → Nat
open Numbers public

read : (X → Nat) → Table X n → Numbers n
read f t = numbers (λ a → f (at (singles t) a)) (λ a b → f (pair-at (singles t) (pairs t) a b)) (λ a b c → f (triple-at (singles t) (pairs t) (triples t) a b c))

all-singles : Numbers n → Family (Var n) m → Nat
all-singles {m = zero}  N _        = 0
all-singles {m = suc m} N (ps , p) = all-singles N ps + one N p

with-each : Numbers n → Family (Var n) m → Var n → Nat
with-each {m = zero}  N _        p = 0
with-each {m = suc m} N (ps , q) p = with-each N ps p + two N q p

each-pair : Numbers n → Family (Var n) m → Nat
each-pair {m = zero}  N _        = 0
each-pair {m = suc m} N (ps , p) = each-pair N ps + with-each N ps p

on-edge : Numbers n → Maybe (Var m) → Family (Var n) m → Var n → Nat
on-edge N nothing  ps p = 0
on-edge N (just i) ps p = two N (at ps i) p

on-edges : Numbers n → Forest m → Family (Var n) m → Nat
on-edges {m = zero}  N _       _        = 0
on-edges {m = suc m} N (F , o) (ps , p) = on-edges N F ps + on-edge N o ps p

edge-with : Numbers n → Maybe (Var m) → Family (Var n) m → Var n → Var n → Nat
edge-with N nothing  ps q p = 0
edge-with N (just i) ps q p = three N (at ps i) q p

edges-with : Numbers n → Forest m → Family (Var n) m → Var n → Nat
edges-with {m = zero}  N _       _        p = 0
edges-with {m = suc m} N (F , o) (ps , q) p = edges-with N F ps p + edge-with N o ps q p

-- For each member, the edges between earlier ones
on-triples : Numbers n → Forest m → Family (Var n) m → Nat
on-triples {m = zero}  N _       _        = 0
on-triples {m = suc m} N (F , _) (ps , p) = on-triples N F ps + edges-with N F ps p

record Limits : Set where
  constructor from-to
  field
    lowest highest : Nat
open Limits public

lower upper : Numbers n → Plan 0 n → Nat
lower {n} N P = (all-singles N (everyone n) + on-triples N (forest-of P) (in-order P (everyone n))) - each-pair N (everyone n)
upper {n} N P = all-singles N (everyone n) - on-edges N (forest-of P) (in-order P (everyone n))

along : Plan 0 n → Numbers n → Limits
along P N = from-to (lower N P) (upper N P)

-- The heaviest forest for these numbers. Every pair may be read.
grown-for : Numbers n → Grown 0 n n
grown-for {n} N = start (two N) (all-pairs n) (between (two N) (named n))

------------------------------------------------------------------------
-- 3. One term after the other

first : List Nat → Nat
first []      = 0
first (k ∷ _) = k

rest : List Nat → List Nat
rest []       = []
rest (_ ∷ ks) = ks

_and_ : Limits → Limits → Limits
p and q = from-to (lowest p + lowest q) (highest p + highest q)

for-each : Nat → (Numbers n → Limits) → (List Nat → List Nat) → Table (List Nat) n → Limits
for-each zero    f from t = from-to 0 0
for-each (suc k) f from t = f (read (λ ks → first (from ks)) t) and for-each k f (λ ks → rest (from ks)) t

-- The ways: the shared forest for all terms, a forest for each term, or the better of the two limits in each term
own : Numbers n → Limits
own N = along (plan (grown-for N)) N

better : Limits → Limits → Limits
better p q = from-to (larger (lowest p) (lowest q)) (smaller (highest p) (highest q))

shared-plan : Table (List Nat) n → Plan 0 n
shared-plan t = plan (grown-for (read added t))

length : {A : Set} → List A → Nat
length []       = 0
length (_ ∷ xs) = suc (length xs)

-- k terms. The table is an argument, so that compiled code computes an entry once, however often it is read.
Way : Set
Way = {n : Nat} → Nat → Table (List Nat) n → Limits

with-plan : Nat → Table (List Nat) n → Plan 0 n → Limits
with-plan k t P = for-each k (along P) (λ ks → ks) t

with-both : Nat → Table (List Nat) n → Plan 0 n → Limits
with-both k t P = for-each k (λ N → better (along P N) (own N)) (λ ks → ks) t

shared separate both cheap : Way
shared   k t = with-plan k t (shared-plan t)
separate k t = for-each k own (λ ks → ks) t
both     k t = with-both k t (shared-plan t)
-- The lower limit of the shared forest, and the upper one of the separate forests: solves nothing that `shared` doesn't solve.
cheap    k t = from-to (lowest (shared k t)) (highest (separate k t))

known : Terms j → Family (Block j) n → Table (List Nat) n
known Ps as = measured (masses Ps) as

limits-by : Way → Terms j → Family (Block j) n → Limits
limits-by way Ps as = way (length Ps) (known Ps as)

-- CA30E's test, for each term: no plan has a heavier forest for its numbers.
tested : Nat → (List Nat → List Nat) → Table (List Nat) n → Bool
tested zero    from t = true
tested (suc k) from t = heaviest (grown-for (read (λ ks → first (from ks)) t)) && tested k (λ ks → rest (from ks)) t
