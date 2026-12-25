{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA18G, a family of trees that spread out and stay wide: a stem of `s` choices, then
-- a complete tree of height `w`, then 2^w tails of `t` choices each, side by side. In the
-- stem and in the tails the left side of each choice fails at once. All choices are fresh,
-- with keys as in CA14G's trees. So 2^w choices wait after each limit from s + w up to
-- s + w + t - 1, and every answer has the price s + w + t.
module CA18G.Workloads where

open import Kics.Base
open import Kics.Runtime

record Shape : Set where
  constructor shape
  field
    stem levels tail : Nat
    paying           : Bool       -- an answer on every tail, or on the last one only
open Shape public

or : Bool → Bool → Bool
or true  _ = true
or false b = b

-- `v` is the number of the tail, from the left.
tailed : Nat → Bool → Nat → ID → Tree Nat
tailed zero    false v i = fail
tailed zero    true  v i = ret v
tailed (suc t) b     v i = choice i fail (tailed t b v (true ∷ i))

spread : (w t : Nat) → (all? last : Bool) → Nat → ID → Tree Nat
spread zero    t all? last v i = tailed t (or all? last) v i
spread (suc w) t all? last v i = choice i (spread w t all? false (v + v) (false ∷ i)) (spread w t all? last (suc (v + v)) (true ∷ i))

grown : (s w t : Nat) → Bool → ID → Tree Nat
grown zero    w t all? i = spread w t all? true 0 i
grown (suc s) w t all? i = choice i fail (grown s w t all? (true ∷ i))

sustained : Shape → Tree Nat
sustained x = grown (stem x) (levels x) (tail x) (paying x) []
