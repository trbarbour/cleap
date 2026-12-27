{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27E, the part that runs. CA24K shows a tuple of selected bits. Here a tuple is taken back
-- to the whole rows that show it. The store's free names are of two kinds. One that a selected
-- coordinate depends on is read from the tuple. Each of the others, a HIDDEN name, takes one
-- Boolean that the caller chooses. All further names are defined by the store. The names are gone
-- through once, and no list of rows or tuples is made. There is no proof here.
module CA27E.Extend where

open import Kics.Base
open import CA13H.Brute using (every)
open import CA13H.Language using (Val ; Problem)
open import CA13H.Store using (Form ; Store ; val ; top ; xor ; solve)
open import CA15D.Rows using (Row ; read ; map)
open import CA21J.Tuples using (Selection)
open import CA24K.Classes using (as-row ; older ; mentions)
open import CA24K.Image using (nought ; turned)

unless-seen : Bool → Nat → Nat
unless-seen true  h = h
unless-seen false h = suc h

-- How many free names no selected coordinate depends on
hidden : (w j : Nat) → Store w → Row w j → Nat
hidden zero    j σ             r = zero
hidden (suc w) j (σ , just h)  r = hidden w j σ (older w j h r)
hidden (suc w) j (σ , nothing) r = unless-seen (mentions w j r) (hidden w j σ (older w j nought r))

-- The bit of the newest name, read from the first coordinate that depends on it, with its sign
by-sign : {w : Nat} → Bool ⊎ Form w → Bool → Bool → Bool
by-sign (inl p) b other = xor p b
by-sign (inr _) b other = other

shown-bit : (w j : Nat) → Row (suc w) j → Val j → Bool
shown-bit w zero    r       v       = false
shown-bit w (suc j) (r , f) (v , b) = by-sign (top w f) b (shown-bit w j r v)

-- What the tuple would be if the newest name were false
turn-if : Bool → (w j : Nat) → Row (suc w) j → Val j → Val j
turn-if true  w j r v = turned w j r v
turn-if false w j r v = v

with-value : {w : Nat} → Form w → Val w → Val (suc w)
with-value {w} h ω = ω , val w ω h

-- The row with the tuple `v` and these bits for the hidden names
extension  : (w j : Nat) (σ : Store w) (r : Row w j) → Val j → Val (hidden w j σ r) → Val w
extension′ : (m : Bool) (w j : Nat) (σ : Store w) (r : Row (suc w) j) → Val j → Val (unless-seen m (hidden w j σ (older w j nought r))) → Val (suc w)
seen-bit   : (b : Bool) (w j : Nat) (σ : Store w) (r : Row (suc w) j) → Val j → Val (hidden w j σ (older w j nought r)) → Val (suc w)
extension zero    j σ             r v c = tt
extension (suc w) j (σ , just h)  r v c = with-value h (extension w j σ (older w j h r) v c)
extension (suc w) j (σ , nothing) r v c = extension′ (mentions w j r) w j σ r v c
extension′ true  w j σ r v c       = seen-bit (shown-bit w j r v) w j σ r v c
extension′ false w j σ r v (c , b) = extension w j σ (older w j nought r) v c , b
seen-bit b w j σ r v c = extension w j σ (older w j nought r) (turn-if b w j r v) c , b

-- The other way: the hidden bits of a row
choices  : (w j : Nat) (σ : Store w) (r : Row w j) → Val w → Val (hidden w j σ r)
choices′ : (m : Bool) (w j : Nat) (σ : Store w) (r : Row (suc w) j) → Val w → Bool → Val (unless-seen m (hidden w j σ (older w j nought r)))
choices zero    j σ             r θ       = tt
choices (suc w) j (σ , just h)  r (ω , b) = choices w j σ (older w j h r) ω
choices (suc w) j (σ , nothing) r (ω , b) = choices′ (mentions w j r) w j σ r ω b
choices′ true  w j σ r ω b = choices w j σ (older w j nought r) ω
choices′ false w j σ r ω b = choices w j σ (older w j nought r) ω , b

-- All rows with this tuple
extensions : (w j : Nat) (σ : Store w) (r : Row w j) → Val j → List (Val w)
extensions w j σ r v = map (extension w j σ r v) (every (hidden w j σ r))

------------------------------------------------------------------------
-- For the caller's conditions. `nothing`: they contradict each other.

hidden-classes : (w j : Nat) → Selection w j → Problem w → Maybe Nat
hidden-classes w j s ds = by (solve w ds)
  where
  by : Maybe (Store w) → Maybe Nat
  by nothing  = nothing
  by (just σ) = just (hidden w j σ (as-row w j s))

rows-with : (w j : Nat) → Selection w j → Problem w → Val j → List (Val w)
rows-with w j s ds v = by (solve w ds)
  where
  by : Maybe (Store w) → List (Val w)
  by nothing  = []
  by (just σ) = extensions w j σ (as-row w j s) v
