{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28N, a stream whose work before its first answer can be counted. The count ends where the
-- first answer is, or at the end if there is none. A road is a search seen the same way: each node
-- that it looks at, and each success where it lies among them. The proofs are in CA28N.Bound.
module CA28N.Later where

open import Kics.Base
open import Kics.Runtime
open import CA13A.Agreement using (onto)
open import CA13A.Stream using (Stream ; yield ; done)
open import CA23R.Streams using (each)
open import CA25O.Delay using (Way)

private variable
  A C X Y : Set

------------------------------------------------------------------------
-- Work, and then a stream that is at its first answer or at its end

data Later (C : Set) : Set where
  work  : Later C → Later C
  ready : Stream C → Later C

now : Later C → Stream C
now (work l)  = now l
now (ready s) = s

cost : Later C → Nat
cost (work l)  = suc (cost l)
cost (ready s) = zero

begins : Stream C → Bool
begins (yield c s) = true
begins (done p)    = false

replies : Later C → Bool
replies l = begins (now l)

------------------------------------------------------------------------
-- A search with each node that it looks at

data Road (X : Set) : Set where
  end  : Status → Road X
  step : Road X → Road X
  here : X → Road X → Road X

strip : Road X → Stream X
strip (end s)    = done s
strip (step r)   = strip r
strip (here x r) = yield x (strip r)

Keep : Set → Set → Set
Keep A X = Nat → Decisions → A → X

road  : Keep A X → Nat → Decisions → Decisions → Tree A → Status → (Status → Road X) → Road X
roadC : Keep A X → Maybe Bool → Nat → Decisions → Decisions → ID → Tree A → Tree A → Status → (Status → Road X) → Road X
road keep n own ε (ret a)        p next = step (here (keep n own a) (next p))
road keep n own ε (choice i l r) p next = step (roadC keep (decided i ε) n own ε i l r p next)
road keep n own ε fail           p next = step (next p)
roadC keep (just false) n       own ε i l r p next = road keep n own ε l p next
roadC keep (just true)  n       own ε i l r p next = road keep n own ε r p next
roadC keep nothing      zero    own ε i l r p next = next cut
roadC keep nothing      (suc n) own ε i l r p next = road keep n ((i , false) ∷ own) ((i , false) ∷ ε) l p λ q → road keep n ((i , true) ∷ own) ((i , true) ∷ ε) r q next

------------------------------------------------------------------------
-- A client that goes on from each success of a road until one of them gives an answer. What comes
-- after that answer is a stream that isn't counted, and the rest is served in the other way.

ask    : (X → Later C) → Way X C → Road X → Status → Later C
served : (X → Later C) → Way X C → Road X → Status → Later C → Later C
taken  : (X → Later C) → Way X C → Road X → Status → Stream C → Later C
ask f others (end s)    p = ready (done (both p s))
ask f others (step r)   p = work (ask f others r p)
ask f others (here x r) p = served f others r p (f x)
served f others r p (work l)  = work (served f others r p l)
served f others r p (ready s) = taken f others r p s
taken f others r p (yield c s) = ready (yield c (onto p s λ q → each others (strip r) q))
taken f others r p (done q)    = ask f others r (both p q)

------------------------------------------------------------------------
-- A road below each success of another one, as one road

append : Road X → (Status → Road X) → Road X
append (end s)    f = f s
append (step r)   f = step (append r f)
append (here x r) f = here x (append r f)

flatten : (X → Road Y) → Road X → Status → Road Y
flatten K (end s)    p = end (both p s)
flatten K (step r)   p = step (flatten K r p)
flatten K (here x r) p = append (K x) λ q → flatten K r (both p q)

------------------------------------------------------------------------
-- What is counted

-- The nodes of the road before its success number k, counted from 0, or before its end
upstream : Nat → Road X → Nat
upstream k       (end s)    = zero
upstream k       (step r)   = suc (upstream k r)
upstream zero    (here x r) = zero
upstream (suc k) (here x r) = upstream k r

unless : Bool → Nat → Nat
unless true  n = zero
unless false n = n

-- The successes, and those refused before one is answered or before the end
count : Stream X → Nat
count (yield x s) = suc (count s)
count (done p)    = zero

rejected : (X → Later C) → Stream X → Nat
rejected g (yield x s) = unless (replies (g x)) (suc (rejected g s))
rejected g (done p)    = zero

------------------------------------------------------------------------
-- The first success of a road is an answer.

first : Road X → Later X
first (end s)    = ready (done s)
first (step r)   = work (first r)
first (here x r) = ready (yield x (strip r))
