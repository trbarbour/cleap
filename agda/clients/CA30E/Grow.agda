{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30E, what computes, second part: a plan is grown from a list of edges. At each step
-- the first edge in the list is taken that leads from a placed member to another one.
--
-- * With the edges of a given forest, in any order and direction, this puts the forest into
--   the order that CA29D's form needs.
-- * With the edges between all members, the heaviest first, it is Prim's way to a forest of
--   the greatest weight.
--
-- An edge may come with an estimate of its weight that is never too low. It is weighed only
-- when it is the first to be taken. Then it goes back to its place in the list.
module CA30E.Grow where

open import Kics.Base
open import Agda.Builtin.Nat using (_<_ ; _==_)
open import CA13H.Language using (Var)
open import CA29D.Forest using (Family ; Forest ; at)
open import CA30E.Plan

private variable
  m k n : Nat

record Edge (n : Nat) : Set where
  constructor edge
  field
    one other : Var n
    weighed   : Bool
    weight    : Nat
open Edge public

-- Before all edges that aren't heavier. So an edge that was just weighed goes before the
-- estimates that it reaches, and they need not be weighed.
insert : Edge n → List (Edge n) → List (Edge n)
insert e []       = e ∷ []
insert e (f ∷ fs) = by (weight e < weight f)
  where
  by : Bool → List (Edge _)
  by true  = f ∷ insert e fs
  by false = e ∷ f ∷ fs

------------------------------------------------------------------------
-- The next edge

-- From a placed member to one that isn't placed
Across : Nat → Nat → Set
Across m k = Var m × Var k

across : Place m k → Place m k → Maybe (Across m k)
across (inl i) (inr r) = just (i , r)
across (inr r) (inl i) = just (i , r)
across (inl _) (inl _) = nothing
across (inr _) (inr _) = nothing

record Found (m k n : Nat) : Set where
  constructor found
  field
    ends   : Across m k
    first  : Edge n
    others : List (Edge n)

next : Family (Place m k) n → List (Edge n) → Maybe (Found m k n)
next at-place []       = nothing
next at-place (e ∷ es) = by (across (at at-place (one e)) (at at-place (other e)))
  where
  later : Maybe (Found _ _ _) → Maybe (Found _ _ _)
  later nothing                 = nothing
  later (just (found x f others)) = just (found x f (e ∷ others))
  by : Maybe (Across _ _) → Maybe (Found _ _ _)
  by (just x) = just (found x e es)
  by nothing  = later (next at-place es)

each : {X Y : Set} → (X → Y) → Family X n → Family Y n
each {n = zero}  f _        = tt
each {n = suc n} f (xs , x) = each f xs , f x

everyone : (n : Nat) → Family (Var n) n
everyone zero    = tt
everyone (suc n) = each inr (everyone n) , inl tt

------------------------------------------------------------------------
-- Growing. `allowed` edges may be weighed. When none is left, the other members are placed
-- without a parent, which is a plan as well.

record Grown (m k n : Nat) : Set where
  constructor grown
  field
    plan    : Plan m k
    weights : Family Nat (m ⊹ k)
    taken   : List (Edge n)
    left    : List (Edge n)
open Grown public

module _ (weigh : Var n → Var n → Nat) where

  first-pick : Var (suc k) × Maybe (Var m) → Grown (suc m) k n → Grown m (suc k) n
  first-pick p (grown P ws ts ls) = grown (p , P) ws ts ls

  measured : Edge n → Edge n
  measured (edge a b _ _) = edge a b true (weigh a b)

  grow  : (allowed m k : Nat) → Family (Place m k) n → Family Nat m → (taken left : List (Edge n)) → Grown m k n
  step  : (allowed m k : Nat) → Family (Place m (suc k)) n → Family Nat m → (taken left : List (Edge n)) → Maybe (Found m (suc k) n) → Grown m (suc k) n
  alone : (allowed m k : Nat) → Family (Place m (suc k)) n → Family Nat m → (taken left : List (Edge n)) → Grown m (suc k) n

  grow allowed m zero    places ws ts es = grown tt ws ts es
  grow allowed m (suc k) places ws ts es = step allowed m k places ws ts es (next places es)

  step allowed       m k places ws ts es nothing                                      = alone allowed m k places ws ts es
  step allowed       m k places ws ts es (just (found x (edge a b _ zero) fs))        = alone allowed m k places ws ts es
  step allowed       m k places ws ts es (just (found (i , r) (edge a b true (suc w)) fs)) =
    first-pick (r , just i) (grow allowed (suc m) k (each (moved k r) places) (ws , suc w) (edge a b true (suc w) ∷ ts) fs)
  step zero          m k places ws ts es (just (found x (edge a b false (suc w)) fs)) = alone zero m k places ws ts es
  step (suc allowed) m k places ws ts es (just (found x (edge a b false (suc w)) fs)) = grow allowed m (suc k) places ws ts (insert (measured (edge a b false (suc w))) fs)

  alone allowed m k places ws ts es = first-pick (inl tt , nothing) (grow allowed (suc m) k (each (moved k (inl tt)) places) (ws , 0) ts es)

  start : Nat → List (Edge n) → Grown 0 n n
  start allowed es = grow allowed 0 n (each inr (everyone n)) tt [] es

------------------------------------------------------------------------
-- A given forest, as a list of edges

as-edges : List (Var n × Var n) → List (Edge n)
as-edges []             = []
as-edges ((a , b) ∷ es) = edge a b true 1 ∷ as-edges es

-- An edge is left over just when it closes a cycle.
whole : Grown 0 n n → Maybe (Plan 0 n)
whole (grown P _ _ [])      = just P
whole (grown P _ _ (_ ∷ _)) = nothing

oriented : List (Var n × Var n) → Maybe (Plan 0 n)
oriented es = whole (start (λ _ _ → 0) 0 (as-edges es))

------------------------------------------------------------------------
-- Edges between all members, with a first estimate

module _ (estimate : Var n → Var n → Nat) where

  from-one : Var n → List (Var n) → List (Edge n) → List (Edge n)
  from-one a []       es = es
  from-one a (b ∷ bs) es = insert (edge a b false (estimate a b)) (from-one a bs es)

  between : List (Var n) → List (Edge n)
  between []       = []
  between (a ∷ as) = from-one a as (between as)

up : List (Var n) → List (Var (suc n))
up []       = []
up (i ∷ is) = inr i ∷ up is

named : (n : Nat) → List (Var n)
named zero    = []
named (suc n) = inl tt ∷ up (named n)

count : {A : Set} → List A → Nat
count []       = 0
count (_ ∷ xs) = suc (count xs)

------------------------------------------------------------------------
-- The test that no forest is heavier: the ends of each edge are joined by edges that weigh at
-- least as much. An edge that wasn't weighed counts with its estimate.

same : Var n → Var n → Bool
same {suc n} (inl _) (inl _) = true
same {suc n} (inl _) (inr _) = false
same {suc n} (inr _) (inl _) = false
same {suc n} (inr i) (inr j) = same i j

joined : Forest m → Family Nat m → Family (Var m) n → Edge n → Bool
joined F ws at-place (edge a b _ zero)    = true
joined F ws at-place (edge a b _ (suc t)) = same (root G (at at-place a)) (root G (at at-place b))
  where G = heavier t F ws

all-joined : Forest m → Family Nat m → Family (Var m) n → List (Edge n) → Bool
all-joined F ws at-place []       = true
all-joined F ws at-place (e ∷ es) = joined F ws at-place e && all-joined F ws at-place es

heaviest : Grown 0 n n → Bool
heaviest {n} (grown P ws ts ls) = all-joined F ws places ts && all-joined F ws places ls
  where
  F = forest-of P
  places = each (position P) (everyone n)
