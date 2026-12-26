{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23K, trees written by hand, for the test to be tried on. No key here is one of a
-- generated program, and no two of the shapes have a key in common unless it is said.
module CA23K.Shapes where

open import Kics.Base
open import Kics.Runtime

-- The keys of a line. `s` is its side.
key : Bool → Nat → ID
key s k = s ∷ ending k
  where
  ending : Nat → ID
  ending zero    = false ∷ []
  ending (suc k) = true ∷ ending k

-- A deep tree with `p` splits, one below the other. It asks for p, p − 1 and so on, down to 0.
line : Bool → Nat → Tree Nat
line s zero    = ret 0
line s (suc k) = choice (key s k) (ret (suc k)) (line s k)

-- The same with one more split at its end, on the key `i`
ending-with : ID → Bool → Nat → Tree Nat
ending-with i s zero    = choice i (ret 0) (ret 100)
ending-with i s (suc k) = choice (key s k) (ret (suc k)) (ending-with i s k)

-- The other line has its first key here, below everything else.
late : Nat → Tree Nat
late zero    = ending-with (key true 0) false zero
late (suc p) = ending-with (key true p) false (suc p)

-- A full tree of depth `d`: 2^d ends, and a key of its own at every split. The number says how
-- often the way went right.
wide : Nat → Tree Nat
wide d = go d (false ∷ false ∷ false ∷ []) 0
  where
  go : Nat → ID → Nat → Tree Nat
  go zero    i a = ret a
  go (suc d) i a = choice i (go d (false ∷ i) a) (go d (true ∷ i) (suc a))
