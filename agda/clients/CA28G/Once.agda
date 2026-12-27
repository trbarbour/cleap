{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28G, the part that runs: CA24K's number of tuples with one recursive result for each
-- power of two. CA15B's `twice^ (suc c)` is written as twice^ c + twice^ c, and that is two calls.
-- CA27F's `power-of` calls itself once and adds the result to itself, so it is the replacement
-- that this step needs, and no third definition is made. There is no proof here.
module CA28G.Once where

open import Kics.Base
open import CA13H.Language using (Problem)
open import CA21J.Tuples using (Selection)
open import CA24K.Classes using (free-classes ; of-all)
open import CA27F.Union using (power-of ; power-or-none) public

-- As CA24K's `most-tuples`: n common bits, k names of the caller, j selected coordinates
most-tuples-once : (n k j : Nat) → Selection (k + n) j → Problem k → Nat
most-tuples-once n k j s cs = power-or-none (free-classes (k + n) j s (of-all n k cs))

------------------------------------------------------------------------
-- An account of the additions, as each definition is written, if no result of a call is kept

additions-twice^ additions-power-of : Nat → Nat
additions-twice^ zero      = 0
additions-twice^ (suc c)   = suc (additions-twice^ c + additions-twice^ c)
additions-power-of zero    = 0
additions-power-of (suc c) = suc (additions-power-of c)
