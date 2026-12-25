{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13B, a tree in which much is pending: k choices down the left, each with a right
-- side that waits until all of the left is done, and then asks for the same choice again.
-- With another item's store it would fail there. The identities are laid out as those of
-- `upTo` after n calls: each is two bits before the last, which it shares.
module CA13B.Workloads where

open import Kics.Base
open import Kics.Runtime
open import CA10C.Chains using (prefix)

down : Nat → Nat → Tree Nat
down k n = go k (prefix n)
  where
  go : Nat → ID → Tree Nat
  go zero    i = ret 0
  go (suc k) i = choice i (go k (false ∷ true ∷ i)) (choice i fail (ret (suc k)))

_ : down 2 1 ≡ choice (false ∷ true ∷ false ∷ [])
                      (choice (false ∷ true ∷ false ∷ true ∷ false ∷ []) (ret 0) (choice (false ∷ true ∷ false ∷ true ∷ false ∷ []) fail (ret 1)))
                      (choice (false ∷ true ∷ false ∷ []) fail (ret 2))
_ = refl
