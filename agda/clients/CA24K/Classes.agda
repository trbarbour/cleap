{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24K, the part that runs. How many tuples can a selection show under the caller's
-- conditions? CA13H's store says which names are free, and what the others are in terms of
-- older ones. The names are gone through once, the newest first. A free name that some selected
-- coordinate depends on is one class, and doubles the number. All others add nothing. No row of
-- bits and no tuple is made. There is no proof here.
module CA24K.Classes where

open import Kics.Base
open import CA13H.Language using (Problem)
open import CA13H.Store using (Form ; Store ; top ; lower ; solve)
open import CA15B.Count using (twice^)
open import CA15D.Rows using (Row ; map)
open import CA18C.Regions using (on-top)
open import CA21J.Tuples using (Selection)

-- The selected coordinates, as forms
as-row : (w j : Nat) → Selection w j → Row w j
as-row w zero    s       = tt
as-row w (suc j) (s , x) = as-row w j s , (false , just x)

-- The newest name is replaced by a form of the older ones.
older : (w j : Nat) → Form w → Row (suc w) j → Row w j
older w zero    h r       = tt
older w (suc j) h (r , f) = older w j h r , lower w h (top w f)

speaks : (w : Nat) → Bool ⊎ Form w → Bool
speaks w (inl _) = true
speaks w (inr _) = false

-- Does a coordinate depend on the newest name?
mentions : (w j : Nat) → Row (suc w) j → Bool
mentions w zero    r       = false
mentions w (suc j) (r , f) = speaks w (top w f) || mentions w j r

if-seen : Bool → Nat → Nat
if-seen true  c = suc c
if-seen false c = c

classes : (w j : Nat) → Store w → Row w j → Nat
classes zero    j σ             r = zero
classes (suc w) j (σ , just h)  r = classes w j σ (older w j h r)
classes (suc w) j (σ , nothing) r = if-seen (mentions w j r) (classes w j σ (older w j (false , nothing) r))

-- `nothing`: the conditions contradict each other.
free-classes : (w j : Nat) → Selection w j → Problem w → Maybe Nat
free-classes w j s ds = by (solve w ds)
  where
  by : Maybe (Store w) → Maybe Nat
  by nothing  = nothing
  by (just σ) = just (classes w j σ (as-row w j s))

power : Maybe Nat → Nat
power nothing  = 0
power (just c) = twice^ c

------------------------------------------------------------------------
-- For a search with n common bits and k that the caller sees, and the caller's conditions

of-all : (n k : Nat) → Problem k → Problem (k + n)
of-all n k = map (on-top n k)

most-tuples : (n k j : Nat) → Selection (k + n) j → Problem k → Nat
most-tuples n k j s cs = power (free-classes (k + n) j s (of-all n k cs))
