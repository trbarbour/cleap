{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30K, the part that runs: CA29I's sessions with one budget, but what they share is
-- charged once. The places of a session are an entry. An entry has an identity, which is a
-- number that is never given twice, and it is never changed: a session that needs other places
-- gets a new entry, and the ones that refer to the old one keep it. A fork refers to the same
-- entry, so it needs no room. An entry is there as long as a session refers to it, and it is
-- charged for all its places, also for those that it has in common with other entries.
--
-- Commands, refusals, policies and requests are CA29I's. A policy is told identities instead
-- of names, and an entry that it names is given up by all sessions that refer to it.
-- No proof is here.
module CA30K.Pool where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_ ; _==_)
open import CA13D.Arithmetic using (_≤ᵇ_)
open import CA14C.Program using (map)
open import CA14C.Project using () renaming (size to length)
open import CA28Q.Bounded using (Bounded ; bounded ; Reply ; request ; evict ; bounded-by)
open import CA29I.Pool public using (Question ; question ; Live ; live ; taken ; beside ; among ; Policy ; keep-all ; oldest-first ; without-places ; limited ; wants
  ; Command ; open-new ; fork ; lookup ; release ; clear ; Refusal ; no-slot ; no-session ; Start ; shared ; cold ; Outcome ; opened ; forked ; answered ; released ; cleared ; declined)
import CA29I.Pool as Each

private variable
  A : Set

------------------------------------------------------------------------
-- 1. Sessions that refer to entries

record Tagged (A : Set) : Set where
  constructor tagged
  field
    on    : Live A
    entry : Maybe Nat   -- the identity of its entry; `nothing` if it has no places

record Pool (A : Set) : Set where
  constructor pool
  field
    slots    : Nat
    budget   : Nat
    next     : Nat              -- the name of the next session
    fresh-id : Nat              -- the identity of the next entry
    sessions : List (Tagged A)  -- the one that was used last comes first

empty : (slots budget : Nat) → Pool A
empty s b = pool s b 0 0 []

name-of : Tagged A → Nat
name-of T = Live.name (Tagged.on T)

charge-of : Tagged A → Nat
charge-of T = Each.charge-of (Tagged.on T)

is : Nat → Maybe Nat → Bool
is i nothing  = false
is i (just j) = i == j

referred : Nat → List (Tagged A) → Bool
referred i []       = false
referred i (T ∷ Ts) = is i (Tagged.entry T) || referred i Ts

if-first : Bool → Nat → Nat
if-first true  c = 0
if-first false c = c

-- What an entry adds to the charge of the sessions behind it: nothing if one of them has it too
adds-to : Maybe Nat → Nat → List (Tagged A) → Nat
adds-to nothing  c Ts = 0
adds-to (just i) c Ts = if-first (referred i Ts) c

-- The charge of a pool: each entry that some session refers to, once
charge : List (Tagged A) → Nat
charge []       = 0
charge (T ∷ Ts) = adds-to (Tagged.entry T) (charge-of T) Ts + charge Ts

-- How many sessions refer to an entry. There are as many sessions as slots at most.
references : List (Tagged A) → Nat
references []       = 0
references (T ∷ Ts) = one (Tagged.entry T) + references Ts
  where
  one : Maybe Nat → Nat
  one nothing  = 0
  one (just _) = 1

------------------------------------------------------------------------
-- 2. Room

-- Each entry once, with its charge, in the order of last use. The first argument is what was listed before.
entries : List Nat → List (Tagged A) → List (Nat × Nat)
entries ns []       = []
entries ns (T ∷ Ts) = by (Tagged.entry T)
  where
  unless : Bool → Nat → List (Nat × Nat)
  unless true  i = entries ns Ts
  unless false i = (i , charge-of T) ∷ entries (i ∷ ns) Ts
  by : Maybe Nat → List (Nat × Nat)
  by nothing  = entries ns Ts
  by (just i) = unless (among i ns) i

-- For a policy: the entry of the session that asks, and then the others. A session without
-- places is told as the next identity, which nobody has.
told-to : Nat → Tagged A → List (Tagged A) → List (Nat × Nat)
told-to i T Ts = by (Tagged.entry T)
  where
  by : Maybe Nat → List (Nat × Nat)
  by nothing  = (i , 0) ∷ entries [] Ts
  by (just j) = (j , charge-of T) ∷ entries (j ∷ []) Ts

emptied-if : Bool → Tagged A → Tagged A
emptied-if true  (tagged S e) = tagged (without-places S) nothing
emptied-if false T            = T

emptied : List Nat → Tagged A → Tagged A
emptied ns T = by (Tagged.entry T)
  where
  by : Maybe Nat → Tagged _
  by nothing  = T
  by (just i) = emptied-if (among i ns) T

-- Only if the wanted places don't fit
roomy    : Policy → (budget fresh wanted : Nat) → Tagged A → List (Tagged A) → Tagged A × List (Tagged A)
roomy-if : Bool → Policy → (budget fresh wanted : Nat) → Tagged A → List (Tagged A) → Tagged A × List (Tagged A)
roomy p b i n T Ts = roomy-if ((n + charge (T ∷ Ts)) ≤ᵇ b) p b i n T Ts
roomy-if true  p b i n T Ts = T , Ts
roomy-if false p b i n T Ts = after (p b n (told-to i T Ts))
  where
  after : List Nat → Tagged _ × List (Tagged _)
  after ns = emptied ns T , map (emptied ns) Ts

------------------------------------------------------------------------
-- 3. Commands

data Keeping : Set where
  stays grows : Keeping

keeping-if : Bool → Keeping
keeping-if true  = grows
keeping-if false = stays

-- So many new places, so many that the session has, and what the entries of the others leave
keeping : (new used left : Nat) → Keeping
keeping zero    u l = stays
keeping (suc n) u l = keeping-if ((u + suc n) ≤ᵇ l)

-- The places that a number needs beyond the charge. If another session has the entry, that one
-- stays, and all places of the longer one are new.
beyond : Bool → (new used : Nat) → Nat
beyond _     zero    u = 0
beyond true  (suc n) u = u + suc n
beyond false (suc n) u = suc n

has-other : Tagged A → List (Tagged A) → Bool
has-other T Ts = by (Tagged.entry T)
  where
  by : Maybe Nat → Bool
  by nothing  = false
  by (just i) = referred i Ts

needs : Tagged A → List (Tagged A) → Nat → Nat
needs T Ts k = beyond (has-other T Ts) (wants (Live.held (Tagged.on T)) k) (charge-of T)

Told : Set → Set
Told A = Outcome A × Pool A

module _ {A : Set} (p : Policy) where

  private
    Found : Set
    Found = Tagged A × List (Tagged A)

  -- The answer is CA28Q's. A longer index is a new entry, for this session alone.
  looked-up-as : (s b x i k : Nat) → Keeping → Found → Told A
  looked-up-as s b x i k stays (T@(tagged (live n q S) e) , Ts) = same (request (limited 0 S) k)
    where
    same : Reply A (Question.width q) → Told A
    same (a , _) = answered (Question.width q) a , pool s b x i (T ∷ Ts)
  looked-up-as s b x i k grows (tagged (live n q S) e , Ts) = longer (request (limited (Bounded.used S + wants S k) S) k)
    where
    longer : Reply A (Question.width q) → Told A
    longer (a , S′) = answered (Question.width q) a , pool s b x (suc i) (tagged (live n q S′) (just i) ∷ Ts)

  looked-up : (s b x i k : Nat) → Found → Told A
  looked-up s b x i k (T , Ts) = looked-up-as s b x i k (keeping (wants (Live.held (Tagged.on T)) k) (charge-of T) (b - charge Ts)) (T , Ts)

  on-lookup : (s b x i k : Nat) → List (Tagged A) → Maybe Found → Told A
  on-lookup s b x i k all nothing         = declined no-session , pool s b x i all
  on-lookup s b x i k all (just (T , Ts)) = looked-up s b x i k (roomy p b i (needs T Ts k) T Ts)

  on-fork : (s b x i : Nat) → Bool → List (Tagged A) → Maybe Found → Told A
  on-fork s b x i _     all nothing                             = declined no-session , pool s b x i all
  on-fork s b x i false all (just _)                            = declined no-slot , pool s b x i all
  on-fork s b x i true  all (just (T@(tagged (live n q S) e) , Ts)) = forked x shared , pool s b (suc x) i (tagged (live x q S) e ∷ T ∷ Ts)

  on-open : (s b x i : Nat) → Bool → List (Tagged A) → Question A → Told A
  on-open s b x i false all q                      = declined no-slot , pool s b x i all
  on-open s b x i true  all q@(question m ws f δ t) = opened x , pool s b (suc x) i (tagged (live x q (bounded-by 0 m ws f δ t)) nothing ∷ all)

  on-release : (s b x i : Nat) → List (Tagged A) → Maybe Found → Told A
  on-release s b x i all nothing         = declined no-session , pool s b x i all
  on-release s b x i all (just (_ , Ts)) = released , pool s b x i Ts

  -- The smaller index is a new entry too. If others have the old one, both are charged, and the
  -- new one may have no room. Then this session has no places.
  smaller : (s b x i : Nat) → Bool → (n : Nat) (q : Question A) (S′ : Bounded A (Question.width q)) → List (Tagged A) → Told A
  smaller s b x i true  n q S′ Ts = cleared , pool s b x (suc i) (tagged (live n q S′) (just i) ∷ Ts)
  smaller s b x i false n q S′ Ts = cleared , pool s b x i (tagged (live n q (evict [] S′)) nothing ∷ Ts)

  cleared-in : (s b x i : Nat) → List Bool → Found → Told A
  cleared-in s b x i bs (tagged (live n q S) nothing , Ts)  = cleared , pool s b x i (tagged (live n q S) nothing ∷ Ts)
  cleared-in s b x i bs (tagged (live n q S) (just j) , Ts) = go (evict bs S)
    where
    go : Bounded A (Question.width q) → Told A
    go S′ = smaller s b x i ((Bounded.used S′ + charge Ts) ≤ᵇ b) n q S′ Ts

  on-clear : (s b x i : Nat) → List Bool → List (Tagged A) → Maybe Found → Told A
  on-clear s b x i bs all nothing  = declined no-session , pool s b x i all
  on-clear s b x i bs all (just F) = cleared-in s b x i bs F

  told : Command A → Pool A → Told A
  told (open-new q)  (pool s b x i all) = on-open s b x i (length all < s) all q
  told (fork n)     (pool s b x i all) = on-fork s b x i (length all < s) all (taken name-of n all)
  told (lookup n k) (pool s b x i all) = on-lookup s b x i k all (taken name-of n all)
  told (release n)  (pool s b x i all) = on-release s b x i all (taken name-of n all)
  told (clear n bs) (pool s b x i all) = on-clear s b x i bs all (taken name-of n all)

  history : List (Command A) → Pool A → List (Told A)
  history []       P = []
  history (c ∷ cs) P = go (told c P)
    where
    go : Told A → List (Told A)
    go (o , P′) = (o , P′) ∷ history cs P′
