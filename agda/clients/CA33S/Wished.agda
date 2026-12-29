{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33S, the part that runs: CA33L's remembered clears over CA33K's map of families. The
-- wishes about one version stand together, under the version and then under the sessions, with
-- their number beside them. The ledger says how many sessions have the version. So whether
-- somebody still keeps it is one subtraction, and no pass over the sessions, the wishes or
-- the names.
--
-- Opening, forks, lookups and releases are CA33K's (`by-family`), and so is the walk that
-- hands out an index (`handed-out`). When a clear is made is CA33L's rule. No proof is here.
module CA33S.Wished where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import CA28Q.Bounded using (Bounded ; evict)
open import CA30K.Pool using (Question ; live ; tagged ; Command ; open-new ; fork ; lookup ; release ; clear ; Outcome ; released ; cleared ; declined ; no-session)
open import CA31L.Common using (Member ; member ; entry-of)
open import CA33K.Families public hiding (given-back ; on-together ; on-clear ; smaller ; onward ; families ; numbers-too ; with-groups)
open import CA33L.Wishes public using (common)

private variable
  A : Set

------------------------------------------------------------------------
-- 1. The wishes about one version

record Asks : Set where
  constructor asks
  field
    many  : Nat                  -- how many there are
    parts : Index (List Bool)    -- what each session gives up, under its name

Wishes : Set
Wishes = Index Asks

or-none : Maybe Asks → Asks
or-none nothing  = asks 0 leaf
or-none (just K) = K

asks-of : Nat → Wishes → Asks
asks-of j W = or-none (find W (path j))

-- A version without wishes isn't kept. The other two cases say the same.
keep-asks : Path → Asks → Wishes → Wishes
keep-asks p (asks zero P)          W = drop p W
keep-asks p (asks (suc c) P) W = put p (asks (suc c) P) W

-- The wish of this session about this version ends, if there is one.
forget : (version : Nat) → Path → Wishes → Wishes
forget j n W = go (path j)
  where
  at : Path → Asks → Maybe (List Bool) → Wishes
  at p (asks c P) nothing  = W
  at p (asks c P) (just _) = keep-asks p (asks (c - 1) (drop n P)) W
  among-its : Path → Asks → Wishes
  among-its p K = at p K (find (Asks.parts K) n)
  go : Path → Wishes
  go p = among-its p (asks-of j W)

forget-of : Maybe Nat → Path → Wishes → Wishes
forget-of nothing  n W = W
forget-of (just j) n W = forget j n W

-- This session has no wish about this version yet.
remember : (version : Nat) → Path → List Bool → Wishes → Wishes
remember j n bs W = go (asks-of j W)
  where
  go : Asks → Wishes
  go (asks c P) = keep-asks (path j) (asks (suc c) (put n bs P)) W

forget-all : Maybe Nat → Wishes → Wishes
forget-all nothing  W = W
forget-all (just j) W = drop (path j) W

------------------------------------------------------------------------
-- 2. The part that all of them give up

meet : Maybe (List Bool) → Maybe (List Bool) → Maybe (List Bool)
meet nothing   r         = nothing
meet (just bs) nothing   = nothing
meet (just bs) (just cs) = common bs cs

or-all : Maybe (List Bool) → Maybe (List Bool)
or-all nothing   = just []
or-all (just bs) = just bs

agreed-in : Index (List Bool) → Maybe (List Bool)
agreed-in leaf         = just []
agreed-in (node l x r) = meet (or-all x) (meet (agreed-in l) (agreed-in r))

------------------------------------------------------------------------
-- 3. A version is given back

-- How many sessions have this version
holders-by : Nat → Ledger → Nat
holders-by j L = by (find (Ledger.rows L) (path j))
  where
  by : Maybe (Nat × Nat) → Nat
  by nothing        = 0
  by (just (n , _)) = suc n

record Heeding (A : Set) : Set where
  constructor heeding
  field
    state  : Grouped A
    wishes : Wishes

-- What is told, and the pool, the wishes and the rows behind it
Said : Set → Set
Said A = (Outcome A × Heeding A) × Ledger

with-these : Wishes → Done A → Said A
with-these W ((o , P) , L) = (o , heeding P W) , L

module _ {A : Set} where

  settled-as : (s b x i m : Nat) → Index (Member A) → Index Group → Clearing → Outcome A → (version : Nat) → (q : Question A) → Bounded A (Question.width q) → (family : Nat) → Ledger → Wishes → Said A
  settled-as s b x i m T F left  o j q S′ f L W = (o , heeding (grouped (named s b x i m T) F) W) , L
  settled-as s b x i m T F frees o j q S′ f L W = with-these (forget-all (just j) W) (handed-out s b x i m o f (just j) q S′ T F (taken-off (just j) L))

  settled-by : (s b x i m : Nat) → Index (Member A) → Index Group → Maybe (List Bool) → Outcome A → (version : Nat) → (q : Question A) → Bounded A (Question.width q) → (family : Nat) → Ledger → Wishes → Said A
  settled-by s b x i m T F nothing   o j q S f L W = (o , heeding (grouped (named s b x i m T) F) W) , L
  settled-by s b x i m T F (just bs) o j q S f L W = go (evict bs S)
    where
    go : Bounded A (Question.width q) → Said A
    go S′ = settled-as s b x i m T F (clearing 0 (Bounded.used S) (Bounded.used S′)) o j q S′ f L W

  -- So many keep the version. Only if there is none, the wishes are looked at.
  settled-if : (s b x i m : Nat) → Index (Member A) → Index Group → (keepers : Nat) → Index (List Bool) → Outcome A → (version : Nat) → (q : Question A) → Bounded A (Question.width q) → (family : Nat) → Ledger → Wishes → Said A
  settled-if s b x i m T F zero    P o j q S f L W = settled-by s b x i m T F (agreed-in P) o j q S f L W
  settled-if s b x i m T F (suc _) P o j q S f L W = (o , heeding (grouped (named s b x i m T) F) W) , L

  -- The question, places and family are those of any session that has the version, or had it
  -- until now.
  settle : Outcome A → (version : Nat) → (q : Question A) → Bounded A (Question.width q) → (family : Nat) → Grouped A → Ledger → Wishes → Said A
  settle o j q S f (grouped (named s b x i m T) F) L W = go (asks-of j W)
    where
    go : Asks → Said A
    go (asks zero P)    = (o , heeding (grouped (named s b x i m T) F) W) , L
    go (asks (suc c) P) = settled-if s b x i m T F (holders-by j L - suc c) P o j q S f L W

  settle-at : Outcome A → Member A → Grouped A → Ledger → Wishes → Said A
  settle-at o (member (tagged (live _ q S) nothing) f)  P L W = (o , heeding P W) , L
  settle-at o (member (tagged (live _ q S) (just j)) f) P L W = settle o j q S f P L W

------------------------------------------------------------------------
-- 4. Commands

  replaced-if : Bool → Maybe Nat → Path → Wishes → Wishes
  replaced-if true  e n W = forget-all e W
  replaced-if false e n W = forget-of e n W

  on-look : (identity : Nat) → Path → Maybe (Member A) → Wishes → Done A → Said A
  on-look i n nothing  W r                  = with-these W r
  on-look i n (just M) W r@((_ , P) , _) = with-these (replaced-if (i < Named.fresh-id (Grouped.pool P)) (entry-of M) n W) r

  on-leave : Path → Maybe (Member A) → Wishes → Done A → Said A
  on-leave n nothing  W r             = with-these W r
  on-leave n (just M) W ((o , P) , L) = settle-at o M P L (forget-of (entry-of M) n W)

  on-wish : Path → List Bool → Maybe (Member A) → Grouped A → Ledger → Wishes → Said A
  on-wish n bs nothing                                                P L W = (declined no-session , heeding P W) , L
  on-wish n bs (just (member (tagged (live _ q S) nothing) f))      P L W = (cleared , heeding P W) , L
  on-wish n bs (just (member (tagged (live _ q S) (just j)) f)) P L W = settle cleared j q S f P L (remember j n bs (forget j n W))

  by-wish : Command A → Heeding A → Ledger → Said A
  by-wish (open-new q)  (heeding P W) L = with-these W (by-family (each (open-new q)) P L)
  by-wish (fork n)     (heeding P W) L = with-these W (by-family (each (fork n)) P L)
  by-wish (lookup n k) (heeding P@(grouped (named s b x i m T) F) W) L = go (find T (path n))
    where
    go : Maybe (Member A) → Said A
    go r = on-look i (path n) r W (on-lookup s b x i m k T F r L)
  by-wish (release n)  (heeding P@(grouped (named s b x i m T) F) W) L = go (path n)
    where
    at : Path → Maybe (Member A) → Said A
    at p r = on-leave p r W (on-release s b x i m p T F r L)
    go : Path → Said A
    go p = at p (find T p)
  by-wish (clear n bs) (heeding P@(grouped (named s b x i m T) F) W) L = go (path n)
    where
    go : Path → Said A
    go p = on-wish p bs (find T p) P L W

  -- The wishes are made up before the next command, as the families are.
  with-asks : (Heeding A → Ledger → List (Said A)) → Outcome A → Grouped A → Wishes → Ledger → List (Said A)
  with-asks next o P leaf           L = ((o , heeding P leaf) , L) ∷ next (heeding P leaf) L
  with-asks next o P W@(node _ _ _) L = ((o , heeding P W) , L) ∷ next (heeding P W) L

  with-families : (Heeding A → Ledger → List (Said A)) → Outcome A → Named A → Index Group → Wishes → Ledger → List (Said A)
  with-families next o P leaf           W L = with-asks next o (grouped P leaf) W L
  with-families next o P F@(node _ _ _) W L = with-asks next o (grouped P F) W L

  with-numbers : (Heeding A → Ledger → List (Said A)) → Outcome A → Named A → Index Group → Wishes → Ledger → List (Said A)
  with-numbers next o (named s b x i zero T)    F W (ledger R zero)    = with-families next o (named s b x i zero T) F W (ledger R zero)
  with-numbers next o (named s b x i zero T)    F W (ledger R (suc c)) = with-families next o (named s b x i zero T) F W (ledger R (suc c))
  with-numbers next o (named s b x i (suc m) T) F W (ledger R zero)    = with-families next o (named s b x i (suc m) T) F W (ledger R zero)
  with-numbers next o (named s b x i (suc m) T) F W (ledger R (suc c)) = with-families next o (named s b x i (suc m) T) F W (ledger R (suc c))

  onward : (Heeding A → Ledger → List (Said A)) → Said A → List (Said A)
  onward next ((o , heeding (grouped P F) W) , L) = with-numbers next o P F W L

  wished : List (Command A) → Heeding A → Ledger → List (Said A)
  wished []       P L = []
  wished (c ∷ cs) P L = onward (wished cs) (by-wish c P L)

nobody-asks : (slots budget : Nat) → Heeding A
nobody-asks s b = heeding (nobody-yet s b) leaf
