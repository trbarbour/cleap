{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35G, the part that runs: CA34G's limits, where the lower one is refined triple by triple. An agenda names each triple that the shared
-- forest or a term's own forest asks for, once, with how often each of them asks. The shared forest's triples stand first. A unit of the
-- budget solves the next triple, for all terms, and adds its masses to the sums that asked for it. Then the triple is
-- forgotten. The upper limits come from each term's own forest and need no triple.
module CA35G.Refining where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _*_)
open import CA13H.Language using (Var)
open import CA27F.Union using (Block ; joint)
open import CA29D.Forest using (Family ; Forest ; at)
open import CA30E.Grow using (plan ; everyone ; each)
open import CA30E.Plan using (Plan ; in-order ; forest-of)
open import CA30R.Ledger using (larger)
open import CA33G.Sum using (Terms ; map)
open import CA34G.Forests

private variable
  j m n : Nat

------------------------------------------------------------------------
-- 1. Three members, in one order

record Three (n : Nat) : Set where
  constructor three-of
  field
    a b c : Var n
open Three public

-- The newest member is the first one.
not-after : Var n → Var n → Bool
not-after {n = suc n} (inl _) _       = true
not-after {n = suc n} (inr a) (inl _) = false
not-after {n = suc n} (inr a) (inr b) = not-after a b

if-so : {A : Set} → Bool → A → A → A
if-so true  x y = x
if-so false x y = y

first-two last-two sorted : Three n → Three n
first-two (three-of a b c) = if-so (not-after a b) (three-of a b c) (three-of b a c)
last-two  (three-of a b c) = if-so (not-after b c) (three-of a b c) (three-of a c b)
sorted w = first-two (last-two (first-two w))

------------------------------------------------------------------------
-- 2. The agenda

-- The triples that CA34G's `on-triples` reads
edge-at : Maybe (Var m) → Family (Var n) m → Var n → Var n → List (Three n)
edge-at nothing  ps q p = []
edge-at (just i) ps q p = three-of (at ps i) q p ∷ []

edges-at : Forest m → Family (Var n) m → Var n → List (Three n)
edges-at {m = zero}  _       _        p = []
edges-at {m = suc m} (F , o) (ps , q) p = edges-at F ps p ++ edge-at o ps q p

triples-in : Forest m → Family (Var n) m → List (Three n)
triples-in {m = zero}  _       _        = []
triples-in {m = suc m} (F , _) (ps , p) = triples-in F ps ++ edges-at F ps p

asked-by : Plan 0 n → List (Three n)
asked-by {n} P = triples-in (forest-of P) (in-order P (everyone n))

-- `uses` has a number for each forest: how often it asks for the triple. Numbers that are missing at the end are 0.
record Item (n : Nat) : Set where
  constructor item
  field
    who  : Three n
    uses : List Nat
open Item public

-- A place for each three members in order, a member may be named twice: the newest member with any two, and then the older ones
Duo Tri : Set → Nat → Set
Duo X zero    = ⊤
Duo X (suc n) = Duo X n × Family X (suc n)
Tri X zero    = ⊤
Tri X (suc n) = Tri X n × Duo X (suc n)

module _ {X : Set} where

  duo-all : (n : Nat) → X → Duo X n
  duo-all zero    x = tt
  duo-all (suc n) x = duo-all n x , each (λ _ → x) (everyone (suc n))

  tri-all : (n : Nat) → X → Tri X n
  tri-all zero    x = tt
  tri-all (suc n) x = tri-all n x , duo-all (suc n) x

  module _ (f : X → X) where

    -- At one place. If the members aren't in order there is no such place, and nothing changes.
    at-one : Var n → Family X n → Family X n
    at-one {n = suc n} (inl _) (xs , x) = xs , f x
    at-one {n = suc n} (inr a) (xs , x) = at-one a xs , x

    at-two : Var n → Var n → Duo X n → Duo X n
    at-two {n = suc n} (inl _) b       (D , xs) = D , at-one b xs
    at-two {n = suc n} (inr a) (inr b) (D , xs) = at-two a b D , xs
    at-two {n = suc n} (inr a) (inl _) D        = D

    at-three : Var n → Var n → Var n → Tri X n → Tri X n
    at-three {n = suc n} (inl _) b       c       (T , D) = T , at-two b c D
    at-three {n = suc n} (inr a) (inr b) (inr c) (T , D) = at-three a b c T , D
    at-three {n = suc n} (inr a) (inr b) (inl _) T       = T
    at-three {n = suc n} (inr a) (inl _) c       T       = T

    -- At all places
    duo-each : Duo X n → Duo X n
    duo-each {n = zero}  _        = tt
    duo-each {n = suc n} (D , xs) = duo-each D , each f xs

    tri-each : Tri X n → Tri X n
    tri-each {n = zero}  _       = tt
    tri-each {n = suc n} (T , D) = tri-each T , duo-each D

once-more skipped : List Nat → List Nat
once-more us = suc (first us) ∷ rest us
skipped []       = []
skipped (u ∷ us) = 0 ∷ u ∷ us

mark : Three n → Tri (List Nat) n → Tri (List Nat) n
mark (three-of a b c) = at-three once-more a b c

mark-all : List (Three n) → Tri (List Nat) n → Tri (List Nat) n
mark-all []       T = T
mark-all (w ∷ ws) T = mark (sorted w) (mark-all ws T)

-- How often each of these forests asks, for all places
marks : List (Plan 0 n) → Tri (List Nat) n
marks {n = n} []       = tri-all n []
marks         (P ∷ Ps) = mark-all (asked-by P) (tri-each skipped (marks Ps))

-- The places as a list, with the names that their members have
module _ {m : Nat} where

  one-items : (Var n → Three m) → Family (List Nat) n → List (Item m)
  one-items {n = zero}  name _         = []
  one-items {n = suc n} name (xs , us) = item (name (inl tt)) us ∷ one-items (λ a → name (inr a)) xs

  two-items : (Var n → Var n → Three m) → Duo (List Nat) n → List (Item m)
  two-items {n = zero}  name _        = []
  two-items {n = suc n} name (D , xs) = one-items (name (inl tt)) xs ++ two-items (λ a b → name (inr a) (inr b)) D

  three-items : (Var n → Var n → Var n → Three m) → Tri (List Nat) n → List (Item m)
  three-items {n = zero}  name _       = []
  three-items {n = suc n} name (T , D) = two-items (name (inl tt)) D ++ three-items (λ a b c → name (inr a) (inr b) (inr c)) T

-- What stands at a place
look-two : Var n → Var n → Duo (List Nat) n → List Nat
look-two {n = suc n} (inl _) b       (D , xs) = at xs b
look-two {n = suc n} (inr a) (inr b) (D , xs) = look-two a b D
look-two {n = suc n} (inr a) (inl _) D        = []

look-three : Var n → Var n → Var n → Tri (List Nat) n → List Nat
look-three {n = suc n} (inl _) b       c       (T , D) = look-two b c D
look-three {n = suc n} (inr a) (inr b) (inr c) (T , D) = look-three a b c T
look-three {n = suc n} (inr a) (inr b) (inl _) T       = []
look-three {n = suc n} (inr a) (inl _) c       T       = []

look : Three n → Tri (List Nat) n → List Nat
look (three-of a b c) = look-three a b c

clear : Three n → Tri (List Nat) n → Tri (List Nat) n
clear (three-of a b c) = at-three (λ _ → []) a b c

-- The places that aren't empty
keep-if : List Nat → Item n → List (Item n) → List (Item n)
keep-if []      i is = is
keep-if (_ ∷ _) i is = i ∷ is

filled : List (Item n) → List (Item n)
filled []       = []
filled (i ∷ is) = keep-if (uses i) i (filled is)

-- In the order in which these triples come, each one the first time. A place is empty as soon as its item is in the list. If anything were left in
-- the table at the end, it would come then.
collected : List (Three n) → Tri (List Nat) n → List (Item n)
next      : Three n → List Nat → List (Three n) → Tri (List Nat) n → List (Item n)
collected []       T = filled (three-items three-of T)
collected (w ∷ ws) T = next (sorted w) (look (sorted w) T) ws T
next w []       ws T = collected ws T
next w (u ∷ us) ws T = item w (u ∷ us) ∷ collected ws (clear w T)

all-asked : List (Plan 0 n) → List (Three n)
all-asked []       = []
all-asked (P ∷ Ps) = asked-by P ++ all-asked Ps

-- First what the first forest asks for, then what the second one asks for besides, and so on. Within a forest, a triple comes with the last of its
-- members, in the order in which the forest has grown.
agenda : List (Plan 0 n) → List (Item n)
agenda Ps = collected (all-asked Ps) (marks Ps)

-- So many items have to be done until nothing is left that the first forest asks for.
one-longer : Nat → Nat → Nat
one-longer zero    zero    = 0
one-longer zero    (suc _) = 1
one-longer (suc k) _       = suc (suc k)

until-first : List (Item n) → Nat
until-first []       = 0
until-first (i ∷ is) = one-longer (until-first is) (first (uses i))

------------------------------------------------------------------------
-- 3. A row for each term

record Row : Set where
  constructor row
  field
    ones twos : Nat                            -- the masses of the members, and those of each two of them
    by-shared : Nat                            -- the triples of the shared forest that are solved
    by-own    : Nat                            -- those of the term's own forest
    top       : Nat                            -- the upper limit by its own forest
open Row public

-- THE BETTER LOWER LIMIT. Triples that are still missing count as 0.
bottom : Row → Nat
bottom r = larger ((ones r + by-shared r) - twos r) ((ones r + by-own r) - twos r)

now : List Row → Limits
now []       = from-to 0 0
now (r ∷ rs) = from-to (bottom r) (top r) and now rs

-- A solved triple with a mass for each term, that the shared forest asks for s times and the term's own one as in the list
add-to : Nat → List Nat → List Nat → List Row → List Row
add-to s us vs []       = []
add-to s us vs (r ∷ rs) = row (ones r) (twos r) (by-shared r + s * first vs) (by-own r + first us * first vs) (top r) ∷ add-to s (rest us) (rest vs) rs

------------------------------------------------------------------------
-- 4. Refining

record State (n : Nat) : Set where
  constructor state
  field
    rows  : List Row
    ahead : List (Item n)
    spent : Nat                                -- the triples solved so far
open State public

module _ {n : Nat} (value : Three n → List Nat) where

  worked : Item n → List Row → List Row
  worked i rs = add-to (first (uses i)) (rest (uses i)) (value (who i)) rs

  -- A budget of so many triples. What isn't needed is not spent.
  refine : Nat → State n → State n
  refine zero    S                     = S
  refine (suc g) (state rs [] d)       = state rs [] d
  refine (suc g) (state rs (i ∷ is) d) = refine g (state (worked i rs) is (suc d))

own-plans : Nat → (List Nat → List Nat) → Table (List Nat) n → List (Plan 0 n)
own-plans zero    from t = []
own-plans (suc k) from t = plan (grown-for (read (λ ks → first (from ks)) t)) ∷ own-plans k (λ ks → rest (from ks)) t

first-rows : List (Plan 0 n) → (List Nat → List Nat) → Table (List Nat) n → List Row
first-rows         []       from t = []
first-rows {n = n} (P ∷ Ps) from t = by (read (λ ks → first (from ks)) t) ∷ first-rows Ps (λ ks → rest (from ks)) t
  where
  by : Numbers n → Row
  by N = row (all-singles N (everyone n)) (each-pair N (everyone n)) 0 0 (upper N P)

-- Before any triple. The table is read for single members and pairs only.
beginning : Nat → Table (List Nat) n → State n
beginning {n} k t = by (own-plans k (λ ks → ks) t)
  where
  by : List (Plan 0 n) → State n
  by Ps = state (first-rows Ps (λ ks → ks) t) (agenda (shared-plan t ∷ Ps)) 0

------------------------------------------------------------------------
-- 5. For blocks

mass-of : Terms j → Family (Block j) n → Three n → List Nat
mass-of Ps as (three-of a b c) = masses Ps (joint (joint (at as a) (at as b)) (at as c))

begun : Terms j → Family (Block j) n → State n
begun Ps as = beginning (length Ps) (known Ps as)

-- First the whole shared lower limit, whatever it costs. `spent` says how much. From there on `refine` takes a budget.
opened : Terms j → Family (Block j) n → State n
opened Ps as = by (begun Ps as)
  where
  by : State _ → State _
  by S = refine (mass-of Ps as) (until-first (ahead S)) S
