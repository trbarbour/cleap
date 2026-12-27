{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27H: sessions as a finite tree. A session is a value, so more than one request can
-- go to it, and each reply has a session of its own behind it. The marked session of step
-- CA25G notes which blocks each request prices.
module CA27H.Forks where

open import Kics.Base
open import Kics.Runtime using (Decisions)
open import CA24I.Session
open import CA25G.Marked

-- All requests that go to one session: the first one, what goes to the session behind it, and
-- the others.
data Forks : Set where
  none : Forks
  ask  : (r : Request) (below beside : Forks) → Forks

-- One request after the other, and the same requests k times from one session
line : List Request → Forks
line []       = none
line (r ∷ rs) = ask r (line rs) none

fan : Nat → Forks → Forks → Forks
beside : Forks → Forks → Forks
beside none               more = more
beside (ask r below rest) more = ask r below (beside rest more)
fan zero    fs more = more
fan (suc k) fs more = beside fs (fan k fs more)

-- How many lines of requests there are. One that ends at once isn't counted.
at-least-one : Nat → Nat
at-least-one zero    = 1
at-least-one (suc n) = suc n

ends : Forks → Nat
ends none                = 0
ends (ask r below rest) = at-least-one (ends below) + ends rest

module _ {M A : Set} (f : Nat) (δ : Decisions) where

  -- What the whole tree prices, request by request
  charges : Forks → Marked {M} {A} → List M
  charge  : Forks → List M × (Reply A × Marked {M} {A}) → List M
  charges none               S = []
  charges (ask r below rest) S = charge below (answer′ f δ r S) ++ charges rest S
  charge below (is , a , S′) = is ++ charges below S′

  -- The replies of the marked sessions, and of CA24I's own
  marked-replies : Forks → Marked {M} {A} → List (Reply A)
  marked-reply   : Forks → List M × (Reply A × Marked {M} {A}) → List (Reply A)
  marked-replies none               S = []
  marked-replies (ask r below rest) S = marked-reply below (answer′ f δ r S) ++ marked-replies rest S
  marked-reply below (is , a , S′) = a ∷ marked-replies below S′

module _ {A : Set} (f : Nat) (δ : Decisions) where

  tree-replies : Forks → Session {A} → List (Reply A)
  tree-reply   : Forks → Reply A × Session {A} → List (Reply A)
  tree-replies none               S = []
  tree-replies (ask r below rest) S = tree-reply below (answer f δ r S) ++ tree-replies rest S
  tree-reply below p = fst p ∷ tree-replies below (snd p)
