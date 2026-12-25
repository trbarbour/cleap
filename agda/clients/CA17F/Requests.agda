{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA17F, one request to CA14G's kept search, as a function whose result is a record.
-- There are six forms. They compute the same (CA17F.Same). What differs is how much of the
-- request Agda writes into a client's code, and how often. No proof is here.
module CA17F.Requests where

open import Kics.Base
open import Kics.Runtime
open import CA14G.Machine using (onto; module Keep)
open Keep

by-one : Nat → Nat
by-one g = g

begin : {A : Set} → Nat → Tree A → Search A
begin n t = search′ zero (start n [] t)

record Reply (A : Set) : Set where
  constructor reply
  field
    got  : List A
    rest : Search A
open Reply public

paused : {A : Set} → Search A → Reply A
paused (search′ g (state vs k ws)) = reply (onto vs []) (search′ g (state [] k ws))

-- 1. As one would write it.
plain : {A : Set} → (k q : Nat) → Search A → Reply A
plain k q s = paused (ask by-one k q s)

-- 2. A record without eta, so that a match on it can't be replaced by its two fields. It
-- doesn't help: Agda unfolds the request until it sees `firm`, and needs no match.
record Firm (A : Set) : Set where
  no-eta-equality
  pattern
  constructor firm
  field
    got′  : List A
    rest′ : Search A
open Firm public

settled : {A : Set} → Search A → Firm A
settled (search′ g (state vs k ws)) = firm (onto vs []) (search′ g (state [] k ws))

fixed : {A : Set} → (k q : Nat) → Search A → Firm A
fixed k q s = settled (ask by-one k q s)

-- 3. Data, so there are no fields. It doesn't help either, for the same reason.
data Box (A : Set) : Set where
  box : List A → Search A → Box A

packed : {A : Set} → Search A → Box A
packed (search′ g (state vs k ws)) = box (onto vs []) (search′ g (state [] k ws))

boxed : {A : Set} → (k q : Nat) → Search A → Box A
boxed k q s = packed (ask by-one k q s)

-- 4 to 6: no other module can unfold these.
opaque

  sealed : {A : Set} → (k q : Nat) → Search A → Reply A
  sealed k q s = paused (ask by-one k q s)

  -- There is no result that a client could name. What it does with the two parts is an
  -- argument, so they are computed before it gets them.
  handed : {A B : Set} → (k q : Nat) → Search A → (List A → Search A → B) → B
  handed {A} {B} k q s use = hand (ask by-one k q s)
    where
    hand : Search A → B
    hand (search′ g (state vs k ws)) = use (onto vs []) (search′ g (state [] k ws))

  -- Wrong on purpose: a search for each part, whatever the client does. The first part is
  -- not written `got (paused …)`: Agda would see `reply (got x) (rest x)`, and make it `x`.
  twice : {A : Set} → (k q : Nat) → Search A → Reply A
  twice k q s = reply (onto (latest (now′ (ask by-one k q s))) []) (rest (paused (ask by-one k q s)))

------------------------------------------------------------------------
-- Several requests, one after the other: what each gave, and what is left

-- As CA14G.Demand.requests is written, with names in a `where`.
listed : {A : Set} → List (Nat × Nat) → Search A → List (List A) × Search A
listed []             s = [] , s
listed ((k , q) ∷ qs) s = (fst c ∷ fst r) , snd r
  where
  a = ask by-one k q s
  c = collect (now′ a)
  r = listed qs (search′ (gap a) (snd c))

-- Each result goes to a function as its argument.
passed : {A : Set} → List (Nat × Nat) → Search A → List (List A) × Search A
passed-on : {A : Set} → List (Nat × Nat) → Search A → List (List A) × Search A
passed []             s = [] , s
passed ((k , q) ∷ qs) s = passed-on qs (ask by-one k q s)
passed-on {A} qs (search′ g (state vs k ws)) = before (passed qs (search′ g (state [] k ws)))
  where
  before : List (List A) × Search A → List (List A) × Search A
  before (vss , s) = (onto vs [] ∷ vss) , s
