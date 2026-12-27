{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28Q: what goes to one session, as a finite tree in the shape of CA27H's. A session is
-- a value, so more than one step can start from it. A step asks for a number or drops a part
-- of the index. No proof is here.
module CA28Q.Forks where

open import Kics.Base
open import CA14C.Program using (Bits)
open import CA25F.Select using (Won)
open import CA27G.Index using (Session ; session)
open import CA28Q.Bounded

private variable
  A : Set
  m : Nat

data Step : Set where
  number : Nat → Step
  drop   : List Bool → Step

data Forks : Set where
  none : Forks
  _then_beside_ : Step → (below beside : Forks) → Forks

-- One step after the other, and k times the same steps from one session
line : List Step → Forks
line []       = none
line (e ∷ es) = e then line es beside none

fan : Nat → Step → Forks → Forks
fan zero    e below = none
fan (suc k) e below = e then below beside fan k e below

steps : Forks → Nat
steps none                     = 0
steps (_ then below beside rest) = suc (steps below) + steps rest

stepped : Step → Bounded A m → List (Maybe (Won m A)) × Bounded A m
stepped (number k) S = one (request S k)
  where
  one : Reply _ _ → List (Maybe (Won _ _)) × Bounded _ _
  one (a , S) = (a ∷ []) , S
stepped (drop bs)  S = [] , evict bs S

-- The replies of the whole tree, and the session behind each step
replies : Forks → Bounded A m → List (Maybe (Won m A))
replies none                       S = []
replies {A = A} {m = m} (e then below beside rest) S = go (stepped e S) ++ replies rest S
  where
  go : List (Maybe (Won m A)) × Bounded A m → List (Maybe (Won m A))
  go (as , S) = as ++ replies below S

sessions : Forks → Bounded A m → List (Bounded A m)
sessions none                       S = []
sessions {A = A} {m = m} (e then below beside rest) S = go (stepped e S) ++ sessions rest S
  where
  go : List (Maybe (Won m A)) × Bounded A m → List (Bounded A m)
  go (_ , S) = S ∷ sessions below S

------------------------------------------------------------------------
-- Two ways to count what a tree keeps

-- Logical: each session's own places. Two sessions that share a place both count it.
logical : List (Bounded A m) → Nat
logical []       = 0
logical (S ∷ Ss) = places (Bounded.index S) + logical Ss

-- Built: the places that are made for the sessions that are kept. A new index has a new place
-- for each open key on the way to its number, and takes all others from the old one. A drop
-- makes the places above it anew.
open import Agda.Builtin.Nat using (_<_)

opens-of : Session A m → Nat
opens-of {m = m} (session _ _ fs _) = opens m fs

built-if : Bool → Room → Nat → Nat
built-if true  fits        n = n
built-if true  nothing-new n = 0
built-if true  full        n = 0
built-if false _           n = 0

built-by : Step → Bounded A m → Nat
built-by (drop bs)  (bounded _ _ _ _ (session _ _ fs t)) = above _ fs bs t
built-by (number k) (bounded l _ s u t)                  = built-if (k < s) (room (adding t k) u l) (opens-of t)

built : Forks → Bounded A m → Nat
built none                       S = 0
built (e then below beside rest) S = built-by e S + built below (snd (stepped e S)) + built rest S
