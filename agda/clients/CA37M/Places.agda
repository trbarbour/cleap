{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37M, the part that runs: where a search can end if so much of its trace has been seen.
--
-- Of a search only the places count here: the limit of each subtree of this round, and how many wait for the
-- next one. What is in them isn't known. `reached` lists all places in which a search can be after what was
-- seen, and `possible` reads off which ends are left. CA37M.Fits proves that these are just the ends of trees.
module CA37M.Places where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_ ; _==_)
open import CA11F.Machine using (length)
open import CA11J.Rounds using (Request)
open import CA35M.Traces using (Trace)
open import CA36M.Partial using (known ; replay-known ; reserve)

-- The limits of the subtrees of this round, the next one first, and how many wait
record Places : Set where
  constructor places
  field
    limits : List Nat
    wait   : Nat

-- The search is over.
none-left : Places
none-left = places [] zero

-- Both sides of each choice that waited, with limit 0
opening : Nat → List Nat → List Nat
opening zero    ns = ns
opening (suc w) ns = opening w (0 ∷ 0 ∷ ns)

-- Where a transition can lead that gave an answer, or gave none. With a subtree at the front it is an answer or a
-- failure, a choice that was made before, a choice that has to wait, or one that is opened.
moves : Places → Bool → List Places
moves (places [] zero)           b     = []
moves (places [] (suc w))        true  = []
moves (places [] (suc w))        false = places (opening w (0 ∷ 0 ∷ [])) zero ∷ []
moves (places (n ∷ ns) w)        true  = places ns w ∷ []
moves (places (zero ∷ ns) w)     false = places ns w ∷ places (zero ∷ ns) w ∷ places ns (suc w) ∷ []
moves (places (suc n ∷ ns) w)    false = places ns w ∷ places (suc n ∷ ns) w ∷ places (n ∷ n ∷ ns) w ∷ []

-- No choice was made before the first transition.
first-moves : (first : Nat) → Bool → List Places
first-moves first   true  = none-left ∷ []
first-moves zero    false = none-left ∷ places [] 1 ∷ []
first-moves (suc n) false = none-left ∷ places (n ∷ n ∷ []) zero ∷ []

------------------------------------------------------------------------
-- All places that can be reached, each of them once

same-list : List Nat → List Nat → Bool
same-list []       []       = true
same-list (m ∷ ms) (n ∷ ns) = (m == n) && same-list ms ns
same-list _        _        = false

same : Places → Places → Bool
same (places ms v) (places ns w) = (v == w) && same-list ms ns

is-in : Places → List Places → Bool
is-in P []       = false
is-in P (Q ∷ Qs) = same P Q || is-in P Qs

if_then_else_ : {A : Set} → Bool → A → A → A
if true  then a else b = a
if false then a else b = b

add : Places → List Places → List Places
add P Qs = if is-in P Qs then Qs else (P ∷ Qs)

add-all : List Places → List Places → List Places
add-all []       Qs = Qs
add-all (P ∷ Ps) Qs = add P (add-all Ps Qs)

from-each : Bool → List Places → List Places
from-each b []       = []
from-each b (P ∷ Ps) = add-all (moves P b) (from-each b Ps)

explore : List Places → Trace → List Places
explore Ps []       = Ps
explore Ps (b ∷ bs) = explore (from-each b Ps) bs

reached : (first : Nat) → Bool → Trace → List Places
reached first b bs = explore (first-moves first b) bs

------------------------------------------------------------------------
-- The ends that are left

-- The fewest transitions to the end: one for each subtree, and one for a new round
at-least : Places → Nat
at-least (places ns zero)    = length ns
at-least (places ns (suc w)) = length ns + suc (suc w + suc w)

-- The end can be here. And it can be that many transitions later, or any number above that.
record Ends-left : Set where
  constructor ends
  field
    here  : Bool
    later : Maybe Nat

with-one : Nat → Ends-left → Ends-left
with-one zero    (ends h m)        = ends true m
with-one (suc k) (ends h nothing)  = ends h (just (suc k))
with-one (suc k) (ends h (just m)) = ends h (just (if suc k < m then suc k else m))

summed : List Places → Ends-left
summed []       = ends false nothing
summed (P ∷ Ps) = with-one (at-least P) (summed Ps)

is-left : Ends-left → (r : Nat) → Bool
is-left (ends h m)        zero    = h
is-left (ends h nothing)  (suc r) = false
is-left (ends h (just m)) (suc r) = m < suc (suc r)

-- After at least one transition
possible : (first : Nat) → Bool → Trace → Ends-left
possible first b bs = summed (reached first b bs)

-- Can the search end just r transitions behind what was seen? Before the first one nothing is seen, and to know
-- that it gave no answer excludes no end.
can-end : (first : Nat) → (seen : Trace) → (r : Nat) → Bool
can-end first []       zero    = false
can-end first []       (suc r) = is-left (possible first false []) r
can-end first (b ∷ bs) r       = is-left (possible first b bs) r

-- With the end as a number of transitions from the beginning
can-end-at : (first : Nat) → (seen : Trace) → (end : Nat) → Bool
can-end-at first seen e = if e < length seen then false else can-end first seen (e - length seen)

------------------------------------------------------------------------
-- What that says of the credit

goes-on : (first : Nat) → Trace → Bool
goes-on first []       = true
goes-on first (b ∷ bs) = by (Ends-left.later (possible first b bs))
  where
  by : Maybe Nat → Bool
  by nothing  = false
  by (just _) = true

-- The search is at T, all before was seen (`earlier`), and `bs` from there on. If it has to be over, the credit is
-- that for its end. If no search has shown this, there is none.
credit : (first T : Nat) (earlier bs : Trace) → List Request → Maybe Nat
credit first T earlier bs rs =
  if goes-on first (earlier ++ bs) then just (replay-known T (known bs nothing) rs)
  else (if can-end first (earlier ++ bs) zero then reserve T bs (just (length bs)) rs else nothing)

-- For an end that is said to be r transitions behind what was seen
credit-to : (first T : Nat) (earlier bs : Trace) (r : Nat) → List Request → Maybe Nat
credit-to first T earlier bs r rs = if can-end first (earlier ++ bs) r then reserve T bs (just (length bs + r)) rs else nothing
