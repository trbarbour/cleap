{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25N, a dear test that fails: a full tree like CA23K's `wide`, where the last end is a
-- split on a key of the first tree. A search with little fuel never comes near to it.
module CA25N.Shapes where

open import Kics.Base
open import Kics.Runtime
open import CA23K.Shapes using (key ; line)

wide-late : Nat → Tree Nat
wide-late d = go d true (false ∷ false ∷ false ∷ []) 0
  where
  go : Nat → Bool → ID → Nat → Tree Nat
  go zero    true  i a = choice (key true 2) (ret a) (ret 100)
  go zero    false i a = ret a
  go (suc d) e     i a = choice i (go d false (false ∷ i) a) (go d e (true ∷ i) (suc a))
