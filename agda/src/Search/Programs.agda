{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA8, the part that runs: the generated programs at an input that arrives at
-- run time, searched once with a fuel that is given separately. No proof about the
-- translation is imported.
module Search.Programs where

open import Kics.Base
open import Kics.Runtime
open import Kics.Examples
open import Link.Read using (Lifted; observe)
open import Meaning.Demand using (Ty; nat; _⊗_; Val)

data Query : Set where
  up-to     : Nat → Query     -- `upTo n`
  two-zeros : Query           -- `twoWayPair`: the pair of zeros, twice

type : Query → Ty
type (up-to _) = nat
type two-zeros = nat ⊗ nat

numᴸ : Nat → Natᴸ
numᴸ zero    = zeroᴸ
numᴸ (suc n) = sucᴸ (numᴸ n)

-- The GENERATED `upToᴸ` and `twoWayPairᴸ`. A call has its callee at the left, as
-- the generator does it (Link.Places).
program : (q : Query) → Supply → Lifted (type q)
program (up-to n) s = upToᴸ (left s) (numᴸ n)
program two-zeros s = twoWayPairᴸ s

tree : (q : Query) → Tree (Val (type q))
tree q = observe (type q) (program q [])

result : (q : Query) → Nat → Outcome (Val (type q))
result q fuel = search fuel [] (tree q)
