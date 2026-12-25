{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA17D, a family of trees for which many choices wait at once, with keys to be
-- chosen: a stem of m choices whose right sides fail, and above it a complete tree. All
-- choices at one depth have the same key, so each decision is met by many paths that
-- decide it differently. At the end of each path its first choice is read again.
module CA17D.Workloads where

open import Kics.Base
open import Kics.Runtime
open import CA10C.Chains using (nested; always; mixed; along)
open import CA11C.Workloads using (after; ones)

-- One answer for each path through the complete tree, its number from the left, twice.
-- One more if the first choice was decided to the right.
growing : (m : Nat) (first : ID) → List ID → Nat → Tree Nat
growing m       i []       v = choice i (ret (v + v)) (ret (suc (v + v)))
growing (suc m) i (j ∷ js) v = choice j (growing m i js v) fail
growing zero    i (j ∷ js) v = choice j (growing zero i js (v + v)) (growing zero i js (suc (v + v)))

broom : Nat → List ID → Tree Nat
broom m []           = ret 0
broom m is@(i ∷ _)   = growing m i is 0

-- The keys for p choices. All of them are one list, which the whole tree shares.
--   close  each key begins the next one, as in the generated programs: 0, 010, 01010, ...
--   wide   as long as those, and two of them soon part
--   deep   h bits that all have, and after them no key begins another: 0, 10, 110, ...
close wide : Nat → List ID
close p = nested always 0 (false ∷ []) p
wide  p = nested mixed 0 (false ∷ []) p

deep : Nat → Nat → List ID
deep h p = along (λ d → after h (ones d)) 0 p

_ : close 3 ≡ (false ∷ []) ∷ (false ∷ true ∷ false ∷ []) ∷ (false ∷ true ∷ false ∷ true ∷ false ∷ []) ∷ []
_ = refl
_ : wide 4 ≡ (false ∷ []) ∷ (false ∷ false ∷ false ∷ []) ∷ (false ∷ true ∷ false ∷ false ∷ false ∷ []) ∷ (false ∷ true ∷ false ∷ true ∷ false ∷ false ∷ false ∷ []) ∷ []
_ = refl
_ : deep 2 2 ≡ (false ∷ false ∷ false ∷ []) ∷ (false ∷ false ∷ true ∷ false ∷ []) ∷ []
_ = refl
