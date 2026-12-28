{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32K, a finite map from names to entries, the part that runs. A name is written as a
-- path of bits, and the entry stands where the path ends. Different names have different paths
-- (`Laws.same-name`), and a path has about as many steps as the name has binary digits,
-- whatever other names there are. Nothing needs to be balanced, and a branch without an entry
-- isn't kept. No proof is here.
module CA32K.Index where

open import Kics.Base
open import Agda.Builtin.Nat using (div-helper ; mod-helper)

private variable
  E F : Set

------------------------------------------------------------------------
-- 1. Paths

Path : Set
Path = List Bool

half : Nat → Nat
half n = div-helper 0 1 n 1

one-left : Nat → Bool
one-left zero    = false
one-left (suc _) = true

odd : Nat → Bool
odd n = one-left (mod-helper 0 1 n 1)

-- Zero ends at once. Any other name tells the parity of the name before it, and goes on with
-- the half of that one. The first number bounds the steps, and the name itself is enough.
path-in : Nat → Nat → Path
path-in zero    n       = []
path-in (suc k) zero    = []
path-in (suc k) (suc n) = odd n ∷ path-in k (half n)

path : Nat → Path
path n = path-in n n

------------------------------------------------------------------------
-- 2. The map

data Index (E : Set) : Set where
  leaf : Index E
  node : Index E → Maybe E → Index E → Index E

find : Index E → Path → Maybe E
find leaf         p           = nothing
find (node l x r) []          = x
find (node l x r) (false ∷ p) = find l p
find (node l x r) (true ∷ p)  = find r p

put : Path → E → Index E → Index E
put []          e leaf         = node leaf (just e) leaf
put []          e (node l _ r) = node l (just e) r
put (false ∷ p) e leaf         = node (put p e leaf) nothing leaf
put (false ∷ p) e (node l x r) = node (put p e l) x r
put (true ∷ p)  e leaf         = node leaf nothing (put p e leaf)
put (true ∷ p)  e (node l x r) = node l x (put p e r)

-- A node, but not an empty one
trim : Maybe E → Index E → Index E → Index E
trim (just e) l              r              = node l (just e) r
trim nothing  leaf           leaf           = leaf
trim nothing  leaf           r@(node _ _ _) = node leaf nothing r
trim nothing  l@(node _ _ _) r              = node l nothing r

drop : Path → Index E → Index E
drop p           leaf         = leaf
drop []          (node l x r) = trim nothing l r
drop (false ∷ p) (node l x r) = trim x (drop p l) r
drop (true ∷ p)  (node l x r) = trim x l (drop p r)

map-maybe : (E → F) → Maybe E → Maybe F
map-maybe g nothing  = nothing
map-maybe g (just e) = just (g e)

-- One pass over all entries: a change of each one, and a sum of numbers
each : (E → F) → Index E → Index F
each g leaf         = leaf
each g (node l x r) = node (each g l) (map-maybe g x) (each g r)

of-maybe : (E → Nat) → Maybe E → Nat
of-maybe f nothing  = 0
of-maybe f (just e) = f e

total : (E → Nat) → Index E → Nat
total f leaf         = 0
total f (node l x r) = of-maybe f x + (total f l + total f r)
