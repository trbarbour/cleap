{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29I, the part that runs: several of CA28Q's sessions at once, with one budget for the
-- places that all of them hold, and one number of sessions that can be there. Sessions may be
-- about different requests. Each has a name, and no name is given twice.
--
-- Each session is charged for all its places, also for those that it shares with others. A
-- number asks CA28Q's `request` with what the others leave of the budget as its limit. If a
-- request or a fork needs more than is there, a `Policy` may name sessions whose places are
-- given up. If there is still no room, a number is answered and nothing is kept, and a fork
-- begins without places. A new session or a fork is declined only if all slots are taken.
-- No proof is here.
module CA29I.Pool where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_ ; _==_)
open import Kics.Runtime using (ID ; Tree ; Decisions)
open import CA13D.Arithmetic using (_≤ᵇ_)
open import CA14C.Program using (Keys)
open import CA14C.Project using () renaming (size to length)
open import CA25F.Select using (Won)
open import CA28Q.Bounded

private variable
  A E : Set
  m : Nat

------------------------------------------------------------------------
-- 1. Sessions that have names

record Question (A : Set) : Set where
  constructor question
  field
    width : Nat
    keys  : Keys width
    fuel  : Nat
    given : Decisions
    plan  : Tree A

record Live (A : Set) : Set where
  constructor live
  field
    name  : Nat
    about : Question A
    held  : Bounded A (Question.width about)

record Pool (A : Set) : Set where
  constructor pool
  field
    slots    : Nat            -- how many sessions there can be
    budget   : Nat            -- how many places they may hold together
    next     : Nat            -- the name of the next one
    sessions : List (Live A)  -- the one that was used last comes first

empty : (slots budget : Nat) → Pool A
empty s b = pool s b 0 []

charge-of : Live A → Nat
charge-of S = Bounded.used (Live.held S)

charge : List (Live A) → Nat
charge []       = 0
charge (S ∷ Ss) = charge-of S + charge Ss

-- The first with this name, and all others
beside : E → Maybe (E × List E) → Maybe (E × List E)
beside x nothing         = nothing
beside x (just (y , ys)) = just (y , x ∷ ys)

taken    : (E → Nat) → Nat → List E → Maybe (E × List E)
taken-if : Bool → (E → Nat) → Nat → E → List E → Maybe (E × List E)
taken name n []       = nothing
taken name n (x ∷ xs) = taken-if (n == name x) name n x xs
taken-if true  name n x xs = just (x , xs)
taken-if false name n x xs = beside x (taken name n xs)

------------------------------------------------------------------------
-- 2. Room. A policy is told the budget, how many places are wanted beyond those that are held,
-- and each session's name and charge. The one that asks comes first, and then the others, the
-- one used last first. It says which ones give up all their places. It may name the first too.

Policy : Set
Policy = (budget wanted : Nat) → List (Nat × Nat) → List Nat

charges : List (Live A) → List (Nat × Nat)
charges []       = []
charges (S ∷ Ss) = (Live.name S , charge-of S) ∷ charges Ss

among : Nat → List Nat → Bool
among n []       = false
among n (k ∷ ks) = (n == k) || among n ks

without-places : Live A → Live A
without-places (live n q S) = live n q (evict [] S)

given-up-if : Bool → Live A → Live A
given-up-if true  S = without-places S
given-up-if false S = S

given-up : List Nat → Live A → Live A
given-up ns S = given-up-if (among (Live.name S) ns) S

all-given-up : List Nat → List (Live A) → List (Live A)
all-given-up ns []       = []
all-given-up ns (S ∷ Ss) = given-up ns S ∷ all-given-up ns Ss

-- Only if the wanted places don't fit
roomy    : Policy → (budget wanted : Nat) → Live A → List (Live A) → Live A × List (Live A)
roomy-if : Bool → Policy → (budget wanted : Nat) → Live A → List (Live A) → Live A × List (Live A)
roomy p b n S Ss = roomy-if ((n + (charge-of S + charge Ss)) ≤ᵇ b) p b n S Ss
roomy-if true  p b n S Ss = S , Ss
roomy-if false p b n S Ss = after (p b n (charges (S ∷ Ss)))
  where
  after : List Nat → Live _ × List (Live _)
  after ns = given-up ns S , all-given-up ns Ss

-- Two policies: nobody gives up places; or the ones that weren't used for the longest time do,
-- until there is room, and none of them if all together aren't enough.
keep-all : Policy
keep-all b n cs = []

private
  -- From the last one on: names, and how many places are still to be found
  oldest-of : Nat → List (Nat × Nat) → Nat × List Nat
  also      : Nat × Nat → Nat × List Nat → Nat × List Nat
  oldest-of n []       = n , []
  oldest-of n (c ∷ cs) = also c (oldest-of n cs)
  also (name , c) (zero , ns)  = zero , ns
  also (name , c) (suc n , ns) = suc n - c , name ∷ ns

  if-enough : Nat × List Nat → List Nat
  if-enough (zero , ns)  = ns
  if-enough (suc _ , ns) = []

  sum : List (Nat × Nat) → Nat
  sum []             = 0
  sum ((_ , c) ∷ cs) = c + sum cs

oldest-first : Policy
oldest-first b n []               = []
oldest-first b n cs@(own ∷ others) = if-enough (oldest-of ((n + sum cs) - b) others)

------------------------------------------------------------------------
-- 3. What a caller asks, and what it is told

data Command (A : Set) : Set where
  open-new : Question A → Command A
  fork     : Nat → Command A              -- a second session that goes on from this one
  lookup   : Nat → Nat → Command A        -- in this session, the success with this number
  release  : Nat → Command A              -- the session isn't used any more
  clear    : Nat → List Bool → Command A  -- CA28Q's `evict`, for a part of its places

data Refusal : Set where
  no-slot no-session : Refusal

-- Does a fork share the places of the first one, or does it begin with none?
data Start : Set where
  shared cold : Start

data Outcome (A : Set) : Set where
  opened   : Nat → Outcome A
  forked   : Nat → Start → Outcome A
  answered : (m : Nat) → Maybe (Won m A) → Outcome A
  released cleared : Outcome A
  declined : Refusal → Outcome A

Told : Set → Set
Told A = Outcome A × Pool A

-- How many places a number would add
wants-if : Bool → Bounded A m → Nat → Nat
wants-if true  S k = adding (Bounded.index S) k
wants-if false S k = 0

wants : Bounded A m → Nat → Nat
wants S k = wants-if (k < Bounded.size S) S k

limited : Nat → Bounded A m → Bounded A m
limited l (bounded _ cs s u i) = bounded l cs s u i

module _ {A : Set} (p : Policy) where

  private
    Found : Set
    Found = Live A × List (Live A)

  -- The others hold what they hold, and all the rest is for this one.
  looked-up : (s b x k : Nat) → Found → Told A
  looked-up s b x k (live n q S , Ss) = with-reply (request (limited (b - charge Ss) S) k)
    where
    with-reply : Reply A (Question.width q) → Told A
    with-reply (a , S′) = answered (Question.width q) a , pool s b x (live n q S′ ∷ Ss)

  copied : (s b x : Nat) → Bool → Found → Told A
  copied s b x true  (S@(live _ q T) , Ss) = forked x shared , pool s b (suc x) (live x q T ∷ S ∷ Ss)
  copied s b x false (S@(live _ q T) , Ss) = forked x cold , pool s b (suc x) (live x q (evict [] T) ∷ S ∷ Ss)

  copied-if-room : (s b x : Nat) → Found → Told A
  copied-if-room s b x (S , Ss) = copied s b x ((charge-of S + (charge-of S + charge Ss)) ≤ᵇ b) (S , Ss)

  -- With the session that was asked for, if there is one
  on-lookup : (s b x k : Nat) → List (Live A) → Maybe Found → Told A
  on-lookup s b x k all nothing         = declined no-session , pool s b x all
  on-lookup s b x k all (just (S , Ss)) = looked-up s b x k (roomy p b (wants (Live.held S) k) S Ss)

  on-fork : (s b x : Nat) → Bool → List (Live A) → Maybe Found → Told A
  on-fork s b x _     all nothing         = declined no-session , pool s b x all
  on-fork s b x false all (just _)        = declined no-slot , pool s b x all
  on-fork s b x true  all (just (S , Ss)) = copied-if-room s b x (roomy p b (charge-of S) S Ss)

  on-open : (s b x : Nat) → Bool → List (Live A) → Question A → Told A
  on-open s b x false all q = declined no-slot , pool s b x all
  on-open s b x true  all q@(question m ws f δ t) = opened x , pool s b (suc x) (live x q (bounded-by 0 m ws f δ t) ∷ all)

  on-release : (s b x : Nat) → List (Live A) → Maybe Found → Told A
  on-release s b x all nothing         = declined no-session , pool s b x all
  on-release s b x all (just (S , Ss)) = released , pool s b x Ss

  on-clear : (s b x : Nat) → List Bool → List (Live A) → Maybe Found → Told A
  on-clear s b x bs all nothing                   = declined no-session , pool s b x all
  on-clear s b x bs all (just (live n q S , Ss)) = cleared , pool s b x (live n q (evict bs S) ∷ Ss)

  told : Command A → Pool A → Told A
  told (open-new q)  (pool s b x all) = on-open s b x (length all < s) all q
  told (fork n)     (pool s b x all) = on-fork s b x (length all < s) all (taken Live.name n all)
  told (lookup n k) (pool s b x all) = on-lookup s b x k all (taken Live.name n all)
  told (release n)  (pool s b x all) = on-release s b x all (taken Live.name n all)
  told (clear n bs) (pool s b x all) = on-clear s b x bs all (taken Live.name n all)

  -- A history: what is told, and the pool behind each command
  history : List (Command A) → Pool A → List (Told A)
  history []       P = []
  history (c ∷ cs) P = go (told c P)
    where
    go : Told A → List (Told A)
    go (o , P′) = (o , P′) ∷ history cs P′
