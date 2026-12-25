{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA12I, the part that runs: one descent of CA10D's trie that either finds the
-- decision or comes back with what is needed to make the two states of a choice. The
-- trie is CA10D's own. No proof is here.
module CA12I.Descent where

open import Kics.Base
open import Kics.Runtime
open import CA10C.Postponed using (postpone)
open import CA10D.Trie
open import CA10J.Searches using (Join; strict; waiting; waitingFrom)
open import CA11B.Strict using (strictly; strictᵗ)

------------------------------------------------------------------------
-- The path: a trie with one open place, written from the root down to the place

data Path (V : Set) : Set where
  here   : Trie V → Trie V → Path V                 -- a node without a value, and what is below it
  beyond : List Bool → Path V                       -- the trie ends, and these bits are left
  under0 : Maybe V → Path V → Trie V → Path V       -- the place is below `false`
  under1 : Maybe V → Trie V → Path V → Path V       -- the place is below `true`

data Descent (V : Set) : Set where
  found : V → Descent V
  open′ : Path V → Descent V

-- The path is written on the way back, so a hit writes none.
on0 : {V : Set} → Maybe V → Trie V → Descent V → Descent V
on0 m r (found v) = found v
on0 m r (open′ p) = open′ (under0 m p r)

on1 : {V : Set} → Maybe V → Trie V → Descent V → Descent V
on1 m l (found v) = found v
on1 m l (open′ p) = open′ (under1 m l p)

ending : {V : Set} → Maybe V → Trie V → Trie V → Descent V
ending (just v) l r = found v
ending nothing  l r = open′ (here l r)

descend : {V : Set} → List Bool → Trie V → Descent V
descend i           leaf         = open′ (beyond i)
descend []          (node m l r) = ending m l r
descend (false ∷ i) (node m l r) = on0 m r (descend i l)
descend (true ∷ i)  (node m l r) = on1 m l (descend i r)

-- One path serves any number of values. Each use copies the nodes on the path, and
-- shares what hangs beside it.
fill : {V : Set} → Path V → V → Trie V
fill (here l r)     v = node (just v) l r
fill (beyond i)     v = put i v leaf
fill (under0 m p r) v = node m (fill p v) r
fill (under1 m l p) v = node m l (fill p v)

------------------------------------------------------------------------
-- The alternative that keeps no path: both states are made on the way back

data Twins (V : Set) : Set where
  found : V → Twins V
  two   : Trie V → Trie V → Twins V

both0 : {V : Set} → Maybe V → Trie V → Twins V → Twins V
both0 m r (found v) = found v
both0 m r (two t u) = two (node m t r) (node m u r)

both1 : {V : Set} → Maybe V → Trie V → Twins V → Twins V
both1 m l (found v) = found v
both1 m l (two t u) = two (node m l t) (node m l u)

both-end : {V : Set} → V → V → Maybe V → Trie V → Trie V → Twins V
both-end a b (just v) l r = found v
both-end a b nothing  l r = two (node (just a) l r) (node (just b) l r)

twins : {V : Set} → V → V → List Bool → Trie V → Twins V
twins a b i           leaf         = two (put i a leaf) (put i b leaf)
twins a b []          (node m l r) = both-end a b m l r
twins a b (false ∷ i) (node m l r) = both0 m r (twins a b i l)
twins a b (true ∷ i)  (node m l r) = both1 m l (twins a b i r)

------------------------------------------------------------------------
-- The searches. They differ from CA11B's strict one and CA10J's waiting one in the three
-- uses of the store. The strict ones use CA11B's `join`, and not the runtime's, which
-- may change (step CA11J).

pathFrom  : {A : Set} → Nat → Trie Bool → Tree A → Outcome A
pathFromC : {A : Set} → Descent Bool → Nat → Trie Bool → Tree A → Tree A → Outcome A
pathFrom n t (ret v)        = outcome (v ∷ []) exhausted
pathFrom n t (choice i l r) = pathFromC (descend i t) n t l r
pathFrom n t fail           = outcome [] exhausted
pathFromC (found false) n       t l r = pathFrom n t l
pathFromC (found true)  n       t l r = pathFrom n t r
pathFromC (open′ p)     zero    t l r = outcome [] cut
pathFromC (open′ p)     (suc n) t l r = strictly (pathFrom n (fill p false) l) (pathFrom n (fill p true) r)

pathWaits  : {A : Set} → Nat → Trie Bool → Tree A → Outcome A
pathWaitsC : {A : Set} → Descent Bool → Nat → Trie Bool → Tree A → Tree A → Outcome A
pathWaits n t (ret v)        = outcome (v ∷ []) exhausted
pathWaits n t (choice i l r) = pathWaitsC (descend i t) n t l r
pathWaits n t fail           = outcome [] exhausted
pathWaitsC (found false) n       t l r = pathWaits n t l
pathWaitsC (found true)  n       t l r = pathWaits n t r
pathWaitsC (open′ p)     zero    t l r = outcome [] cut
pathWaitsC (open′ p)     (suc n) t l r = postpone (pathWaits n (fill p false) l) (pathWaits n (fill p true) r)

twinsFrom  : {A : Set} → Nat → Trie Bool → Tree A → Outcome A
twinsFromC : {A : Set} → Twins Bool → Nat → Trie Bool → Tree A → Tree A → Outcome A
twinsFrom n t (ret v)        = outcome (v ∷ []) exhausted
twinsFrom n t (choice i l r) = twinsFromC (twins false true i t) n t l r
twinsFrom n t fail           = outcome [] exhausted
twinsFromC (found false) n       t l r = twinsFrom n t l
twinsFromC (found true)  n       t l r = twinsFrom n t r
twinsFromC (two _ _)     zero    t l r = outcome [] cut
twinsFromC (two a b)     (suc n) t l r = strictly (twinsFrom n a l) (twinsFrom n b r)

twinsWait  : {A : Set} → Nat → Trie Bool → Tree A → Outcome A
twinsWaitC : {A : Set} → Twins Bool → Nat → Trie Bool → Tree A → Tree A → Outcome A
twinsWait n t (ret v)        = outcome (v ∷ []) exhausted
twinsWait n t (choice i l r) = twinsWaitC (twins false true i t) n t l r
twinsWait n t fail           = outcome [] exhausted
twinsWaitC (found false) n       t l r = twinsWait n t l
twinsWaitC (found true)  n       t l r = twinsWait n t r
twinsWaitC (two _ _)     zero    t l r = outcome [] cut
twinsWaitC (two a b)     (suc n) t l r = postpone (twinsWait n a l) (twinsWait n b r)

-- `inserts` is the landed search: a lookup, and on a miss two ordinary updates.
data Way : Set where
  inserts path at-once : Way

searchBy : {A : Set} → Way → Join → Nat → Tree A → Outcome A
searchBy inserts strict  n x = strictᵗ n leaf x
searchBy inserts waiting n x = waitingFrom n leaf x
searchBy path    strict  n x = pathFrom n leaf x
searchBy path    waiting n x = pathWaits n leaf x
searchBy at-once strict  n x = twinsFrom n leaf x
searchBy at-once waiting n x = twinsWait n leaf x
