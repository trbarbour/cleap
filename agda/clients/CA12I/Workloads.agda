{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA12I. What is measured besides the landed workloads: trees in which the cost of
-- a path would show, and one in which it could not pay.
module CA12I.Workloads where

open import Kics.Base
open import Kics.Runtime
open import CA10C.Chains using (chain; nested; mixed)
open import CA10D.Workloads using (deep)

-- Long keys that part after a few bits: a lookup sees little of them, and so does what
-- it copies. The keys have 2k+1 bits, with k from n up.
sparse : Nat → Nat → Tree Nat
sparse n k = chain (nested mixed n (start n) k)
  where
  start : Nat → ID
  start zero    = false ∷ []
  start (suc n) = false ∷ true ∷ start n

-- One decision at a key of 2n bits, read again `m` times: a hit at each. The key is one
-- list, so what is counted is the reading.
again : Nat → Nat → Tree Nat
again n m = first (deep n)
  where
  more : ID → Nat → Tree Nat
  more i zero    = ret 0
  more i (suc m) = choice i fail (more i m)
  first : ID → Tree Nat
  first i = choice i fail (more i m)

-- `k` choices down the LEFT, whose right sides fail at once, after `n` calls. Every
-- right side waits until all of the left is done, and holds what it will be made from.
leftward : Nat → Nat → Tree Nat
leftward n zero    = ret 0
leftward n (suc k) = choice (deep (n + k)) (leftward n k) fail
